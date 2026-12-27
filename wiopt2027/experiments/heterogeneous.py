"""Paired K4,6 experiment. Run with Python, NumPy and SciPy."""
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog, linear_sum_assignment

M, N, T, REPS = 4, 6, 4096, 32
E = M*N
ROWS = np.arange(M)
Q = int(np.ceil((T/N)**(2/3)))
TAU = N*(Q+1)
D = int(np.ceil(np.log(T)/-np.log(.96)))
AGES = np.arange(1,D+1)
rng_model = np.random.default_rng(781)
PI = rng_model.uniform(.12,.62,E)
THETA = rng_model.uniform(.65,.94,E)


def solve(obj, A, b, bounds):
    res = linprog(obj, A_ub=A, b_ub=b, bounds=bounds, method="highs")
    if not res.success:
        raise RuntimeError(res.message)
    return res.x


def fit(path):
    pi, th = np.zeros(E), np.zeros(E)
    reward = 0
    for cover in range(N):
        edges = N*ROWS+(ROWS+cover)%N
        obs = path[cover*(Q+1):(cover+1)*(Q+1),edges]
        reward += obs.sum()
        for j,e in enumerate(edges):
            origin, dest = obs[:-1,j], obs[1:,j]
            a,b = [dest[origin==s].mean() if np.any(origin==s) else .5 for s in (0,1)]
            # Fit the two rows in maximum total variation.
            x,y,_ = solve([0,0,1], [[1,0,-1],[-1,0,-1],[1,1,-1],[-1,-1,-1],[1,1,0]],
                          [a,-a,b,-b,.998],[(.002,None),(0,.96),(0,None)])
            pi[e],th[e] = x/(1-y),y
    return pi,th,reward


def balance(pi,th):
    up = pi[:,None]*(1-th[:,None]**AGES)
    down = ((1-pi)*(1-th))[:,None]
    price = np.zeros(M+N)
    for iteration in range(10000):
        c = (price[:M,None]+price[None,M:]).reshape(E,1)
        values = (up*(1-c)-down*c)/(up+down*AGES)
        t = values.argmax(axis=1)
        w = np.maximum(0,values[np.arange(E),t]).reshape(M,N)
        grad = price-np.r_[w.sum(axis=1),w.sum(axis=0)]
        if abs(grad).sum() <= 1/T:
            break
        price = np.maximum(0,price-grad/(1+2*N))
    else:
        raise RuntimeError("price iteration limit")
    # Independent dual-feasibility check at every age of the fitted planner.
    h = w.reshape(E,1)
    pot = np.maximum(0,1-c-h)/down
    assert np.max(up*pot-c-AGES*h)<1e-8
    return t+1,w.ravel()>0


def upper():
    # Joint true-model dual; at bad ages greater than D use stationary
    # probability as a uniform upper envelope. Good is tightest at age one.
    A,b = [],[]
    for e in range(E):
        for age,factor,r in [(1,-(1-PI[e])*(1-THETA[e]),1)]+[
                (t,PI[e]*(1-THETA[e]**t),0) for t in AGES]+[(D+1,PI[e],0)]:
            row = np.zeros(M+N+2*E)
            row[e//N]=row[M+e%N]=-1
            row[M+N+e]=-age
            row[M+N+E+e]=factor
            A.append(row)
            b.append(-r)
    obj=np.r_[np.ones(M+N+E),np.zeros(E)]
    x=solve(obj,A,b,(0,None))
    # Treat each stored binary64 value as an exact rational. The solver
    # proposes prices. The following calculation certifies the upper bound.
    return certify_upper(x)


def certify_upper(x):
    if len(x) != M+N+2*E or not np.isfinite(x).all() or min(x) < 0:
        raise ValueError("invalid price vector")
    z = [Fraction.from_float(float(v)) for v in x]
    deficit = Fraction(0)
    for e in range(E):
        pi, theta = (Fraction.from_float(float(v)) for v in (PI[e], THETA[e]))
        c = z[e//N] + z[M+e%N]
        w, span = z[M+N+e], z[M+N+E+e]
        # Good-state RHS decreases with age. The tail envelope dominates
        # every omitted bad age since span and w are nonnegative.
        deficit = max(deficit, 1-(1-pi)*(1-theta)*span-c-w,
                      pi*span-c-(D+1)*w)
        power = Fraction(1)
        for age in range(1, D+1):
            power *= theta
            deficit = max(deficit, pi*(1-power)*span-c-age*w)
    # Each time-price increment adds age * deficit to the left side.
    gain = sum(z[:-E]) + E*deficit
    finite = gain + (E+sum(z[-E:]))/T
    if gain > Fraction("3.21490") or finite > Fraction("3.23528"):
        raise ArithmeticError("reported upper certificate not reproduced")
    print("exact check: maximum deficit", float(deficit))
    return float(gain), float(finite)


def complete(edges):
    rows={e//N for e in edges}
    cols={e%N for e in edges}
    return edges+[r*N+c for r,c in zip((i for i in range(M) if i not in rows),
                                        (i for i in range(N) if i not in cols))]


def bpm(path,threshold,active,rng):
    retained=np.flatnonzero(active)
    cursor=0
    last=np.full(E,-T)
    good=np.zeros(E,bool)
    total=0
    for t in range(TAU,T):
        if cursor<len(retained):
            chosen=[retained[cursor]]
            cursor+=int(path[t,chosen[0]]==0)
        else:
            chosen=list(np.flatnonzero(good))
            rows={e//N for e in chosen}
            cols={e%N for e in chosen}
            eligible=active & ~good & (t-last>=threshold)
            for e in rng.permutation(np.flatnonzero(eligible)):
                if e//N not in rows and e%N not in cols:
                    chosen.append(e)
                    rows.add(e//N)
                    cols.add(e%N)
        total+=path[t,complete(chosen)].sum()
        last[chosen]=t
        good[chosen]=path[t,chosen]
    return total


def myopic(path,pi,th):
    beliefs=pi.copy()
    for k in range(N):
        e=ROWS*N+(ROWS+k)%N
        end=(k+1)*(Q+1)-1
        beliefs[e]=pi[e]+(path[end,e]-pi[e])*th[e]**(TAU-end)
    total=0
    for t in range(TAU,T):
        e=ROWS*N+linear_sum_assignment(-beliefs.reshape(M,N))[1]
        total+=path[t,e].sum()
        beliefs[e]=path[t,e]
        beliefs=pi+(beliefs-pi)*th
    return total


def clrmr(path):
    anchor=np.full(E,-1)
    count=np.zeros(E)
    wins=np.zeros(E)
    used=0
    initial=0
    fresh=True
    total=0
    for obs in path:
        if fresh:
            if initial<E:
                e=complete([initial])
            else:
                index=wins/count+np.sqrt(2*np.log(max(2,used))/count)
                e=ROWS*N+linear_sum_assignment(-index.reshape(M,N))[1]
            inside=False
            fresh=False
        y=obs[e]
        total+=y.sum()
        missing=anchor[e]<0
        anchor[np.asarray(e)[missing]]=y[missing]
        hit=np.array_equal(y,anchor[e])
        if initial<E:
            sample=True
            fresh=hit
            initial+=int(hit)
        else:
            sample=(inside and not hit) or (not inside and hit)
            fresh=inside and hit
            inside=inside or hit
        if sample:
            count[e]+=1
            wins[e]+=y
            used+=1
    return total


if __name__=="__main__":
    results=[]
    print("q, cap, upper",Q,D,upper(),flush=True)
    for rep in range(REPS):
        rng=np.random.default_rng(8300+rep)
        path=np.empty((T,E),dtype=np.int8)
        path[0]=rng.random(E)<PI
        for t in range(1,T):
            path[t]=rng.random(E)<(PI+(path[t-1]-PI)*THETA)
        start=time.perf_counter()
        pi,th,explore=fit(path)
        threshold,active=balance(pi,th)
        fit_sec=time.perf_counter()-start
        start=time.perf_counter()
        b=bpm(path,threshold,active,np.random.default_rng(9300+rep))
        bpm_sec=time.perf_counter()-start
        results.append([(explore+b)/T,(explore+myopic(path,pi,th))/T,clrmr(path)/T,
                        fit_sec,bpm_sec])
    x=np.array(results)
    print("means",x.mean(axis=0),"SE",x.std(axis=0,ddof=1)/np.sqrt(REPS))
    print("median seconds",np.median(x[:,3:],axis=0))
    print("paired BPM minus comparators", (x[:,0,None]-x[:,1:3]).mean(axis=0),
          (x[:,0,None]-x[:,1:3]).std(axis=0,ddof=1)/np.sqrt(REPS))
