"""Reproduce the revision experiments: python review.py (numpy, scipy, matplotlib)."""
from pathlib import Path
from itertools import permutations
import numpy as np
import matplotlib.pyplot as plt
plt.rcParams["pdf.fonttype"] = 42

OUT = Path(__file__).resolve().parent
TS = [64, 128, 256, 512, 1024]
N = 2048


def probabilities(x, y):
    return np.stack(((1-x)*(1-y), x+y-2*x*y, x*y), axis=-1)


def dp(T, s):
    # i successful edges in last matching, j in other, other age d.
    theta = 2*s-1
    ages = np.arange(T+2)
    power = theta**ages
    power[-1] = 0  # unused matching at stationary prior
    plus, minus = (1+power)/2, (1-power)/2
    law = np.stack([probabilities(minus,minus), probabilities(plus,minus),
                    probabilities(plus,plus)])
    old = np.zeros((3,3,len(ages)))
    decisions = np.zeros((T+1,*old.shape), dtype=bool)
    after = np.minimum(ages+1,T+1)
    for h in range(1,T+1):
        keep = np.einsum('ik,kjd->ijd', law[:,1], old[:,:,after])
        keep += (law[:,1,1]+2*law[:,1,2])[:,None,None]
        switch = np.einsum('jdk,ki->ijd', law, old[:,:,2])
        switch += (law[:,:,1]+2*law[:,:,2])[None,:,:]
        decisions[h] = switch > keep+1e-12
        new = np.maximum(keep,switch)
        if h == T:
            value = 1 + np.dot([.25,.5,.25],old[:,0,-1])
        old = new
    return value, decisions


def threshold(s, T):
    # At uniform prices c=(m+n)h on K22. Good tight at one.
    # Bad tight where a(t)/(4+t) is maximal.
    D=max(1,int(np.ceil(np.log(T)/-np.log(.95))))
    t=np.arange(1,D+1)
    ratios=(1-(2*s-1)**t)/2/(4+t)
    j=int(np.argmax(ratios))
    h=ratios[j]/(1-s+5*ratios[j])
    return t[j],12*h


def small(T, mode, learned=True):
    rng=np.random.default_rng(71000+T)
    tie=np.random.default_rng(91000+T)
    rows=np.arange(N)
    q=int(np.ceil((T/2)**(2/3)))
    tau=2*(q+1) if learned and mode!='clr' else 0
    state=rng.integers(2,size=(N,2,2))
    last=np.zeros_like(state)
    age=np.full_like(state,T+1)
    a=np.zeros(N,dtype=int)
    prior=state[:,0,:].copy()
    same=np.zeros(N)
    fit=np.full(N,2)
    models=np.array([.5,.7,.9])
    thresholds=np.array([threshold(s,T)[0] for s in models])
    total=np.zeros(N); designated=np.zeros(N)
    blocks=np.zeros(N,int); phase=np.zeros(N,int)
    anchor=np.zeros_like(state); cnt=np.zeros((N,2)); wins=cnt.copy()
    init=np.zeros(N,int)
    for t in range(T):
        flags=np.ones((N,2),bool)
        if t<tau:
            a[:]=t//(q+1)
        else:
            if t==tau and tau:
                # Symmetric homogeneous submodel: project pooled stay frequency to grid.
                fit=np.abs(same[:,None]/(4*q)-models).argmin(1)
            if mode=='clr':
                fresh=phase==0
                index=(wins+2*np.sqrt(2*np.log(1+cnt.sum(1))[:,None]*cnt))/np.maximum(1,cnt)
                chosen=np.where(blocks<4,blocks//2,index.argmax(1))
                a=np.where(fresh,chosen,a)
            elif mode in ('oracle','fitted'):
                other=1-a
                if t:
                    for k in range(3):
                        mask=fit==k if mode=='fitted' else np.full(N,k==2)
                        a[mask]^=DPS[k][T-t,last[rows,a].sum(1)[mask],
                            last[rows,other].sum(1)[mask],age[rows,other,0][mask]]
            elif mode=='myopic':
                power=(2*models[fit,None,None]-1)**age
                belief=np.where(age>T,.5,.5+(last-.5)*power)
                a=np.where(belief.sum(2)[rows,1-a]>belief.sum(2)[rows,a]+1e-12,1-a,a)
            else:
                good=last.astype(bool)
                ready=good | (age>=thresholds[fit,None,None])
                # Keep all good edges (one orientation), else random greedy over ready edges.
                priority=tie.random(state.shape)
                rank=np.where(good,2+priority,np.where(ready,priority,-1)).max(2)
                a=np.where(rank[:,1]>rank[:,0],1,0)
                flags=ready[rows,a].copy()
                clearing=init<4
                a[clearing]=init[clearing]//2
                flags[clearing]=False
                flags[rows[clearing],init[clearing]%2]=True
        obs=state[rows,a]
        total+=obs.sum(1); designated+=(flags*obs).sum(1)
        if t<tau and t%(q+1):
            same+=(obs==prior).sum(1)
        prior=obs.copy()
        if mode=='clr':
            new=(phase==0)&(blocks<4)&(blocks%2==0)
            anchor[rows[new],a[new]]=obs[new]
            hit=(anchor[rows,a]==obs).all(1)
            initblock=blocks<4
            use=np.where(initblock,True,(phase!=2)&(hit|(phase==1)))
            # phase 1 = inside cycle; return observation is SB3, excluded.
            use &= initblock | ~((phase==1)&hit)
            done=hit & (initblock | (phase==1))
            cnt[rows,a]+=use
            wins[rows,a]+=use*obs.sum(1)
            phase=np.where(done,0,np.where((phase==1)|hit|initblock,1,3))
            blocks+=done
        age=np.minimum(age+1,T+1)
        if mode.startswith('bpm') and t>=tau:
            init+=clearing & (obs[rows,init%2]==0)
            if mode=='bpm-feedback':
                flags[~clearing]=True
        for b in range(2):
            mask=flags[:,b]
            age[rows[mask],a[mask],b]=1
            last[rows[mask],a[mask],b]=obs[mask,b]
        state^=(rng.random(state.shape)>.9)
    return total,designated


def iid_large(T):
    # K23, independent stationary Bernoulli states (identical transition rows).
    p=np.array([[.75,.65,.2],[.8,.3,.55]])
    match=np.array(list(permutations(range(3),2)))
    score=p[0,match[:,0]]+p[1,match[:,1]]
    q=int(np.ceil((T/3)**(2/3))); tau=3*(q+1)
    rng=np.random.default_rng(30000+T)
    fitted=rng.binomial(q,p,size=(N,2,3))/q
    choice=(fitted[:,0,match[:,0]]+fitted[:,1,match[:,1]]).argmax(1)
    return T*max(score)-(q+1)*p.sum()-(T-tau)*score[choice]


if __name__=='__main__':
    points=[]
    for T in TS:
        plans=[dp(T,s) for s in (.5,.7,.9)]
        opt=plans[-1][0]; DPS=[x[1] for x in plans]
        vals={k:small(T,k) for k in ['fitted','oracle','myopic','bpm','bpm-feedback','clr']}
        known=small(T,'bpm',False)
        fixed=np.ones(N)*T
        reg=opt-vals['fitted'][0]; big=iid_large(T)
        points.append([reg.mean(),big.mean(),reg.std(ddof=1)/N**.5,big.std(ddof=1)/N**.5])
        print(T,'opt',opt,'rewards', {k:round(v[0].mean()/T,5) for k,v in vals.items()},
              'known_bpm',known[0].mean()/T,'designated',known[1].mean()/T,
              'decomp',opt-vals['oracle'][0].mean(),(vals['oracle'][0]-vals['fitted'][0]).mean(),
              (vals['fitted'][0]-vals['bpm'][0]).mean(),'reg',points[-1],flush=True)
    points=np.array(points)
    for i,label in enumerate(['persistent $K_{2,2}$','i.i.d. $K_{2,3}$']):
        slope,intercept=np.polyfit(np.log(TS),np.log(points[:,i]),1)
        print(label,slope,np.exp(intercept))
        plt.errorbar(TS,points[:,i],yerr=1.96*points[:,i+2],marker='o',label=label)
    plt.xscale('log');plt.yscale('log');plt.xlabel('Horizon $T$');plt.ylabel('Expected regret (successes)')
    plt.legend();plt.tight_layout();plt.savefig(OUT/'regret.pdf');print('dual',threshold(.9,1024))
    print("known myopic",small(1024,'myopic',False)[0].mean()/1024)
    z=.05; successes=0.
    for _ in range(64):
        successes+=z
        z=.05+(.9905-.05)*z
    print("rare-good mean and fixed fraction",successes/64,.05*64/successes)
