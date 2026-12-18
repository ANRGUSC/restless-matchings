// Binary CCM-BPM on K(2,3), following wiopt2027/experiments/heterogeneous.py.
// Edges 0..2 serve the first user, edges 3..5 the second.
const edges = [0,1,2,3,4,5], cover = [[0,4],[1,5],[2,3]]
const pairs = [...cover,[0,5],[1,3],[2,4]]
function random(seed) {
  let state = seed >>> 0
  return () => ((state = (Math.imul(1664525,state)+1013904223) >>> 0) / 4294967296)
}

// Nearest fit to the empirical success probabilities after failure and success.
// Intersect each row's error interval with [.002,.998] and enforce 0 <= y-x <= .96.
function fit(a,b) {
  const r = Math.max(0,.002-a,b-.998,.002-b,a-.998,(a-b)/2,(b-a-.96)/2)
  const x = Math.max(.002,a-r,b-r-.96)
  const y = Math.max(x,b-r)
  const theta = y-x
  return [x/(1-theta),theta]
}

function plan(model,T) {
  const ages = Math.ceil(Math.log(T)/-Math.log(.96))
  const curves = model.map(([pi,h])=>Array.from({length:ages},(_,j)=>{
    const u=pi*(1-h**(j+1)), d=(1-pi)*(1-h)
    return [u/(u+d*(j+1)),(u+d)/(u+d*(j+1))]
  }))
  let prices = [0,0,0,0,0]
  for(let step=0;step<10000;step++) {
    const residual = prices.slice()
    const waits = edges.map(e=>{
      const i = Math.floor(e/3), j = 2+e%3, c=prices[i]+prices[j]
      let best=0, wait=Infinity
      curves[e].forEach(([u,v],k)=>{
        const score=u-c*v
        if(score>best) {best=score; wait=k+1}
      })
      residual[i]-=best
      residual[j]-=best
      return wait
    })
    if(residual.reduce((sum,x)=>sum+Math.abs(x),0)<=1/T) return waits
    prices=prices.map((x,i)=>Math.max(0,x-residual[i]/7))
  }
  throw Error('Prices did not converge. Try another seed.')
}

function trial(T,h,seed) {
  const draw=random(seed), order=random(seed^0xcafe)
  const q=Math.ceil((T/3)**(2/3)), start=3*(q+1)
  const pi=[.62,.24,.45,.55,.48,.17]
  const path=Array.from({length:T},()=>[])
  edges.forEach(e=>{
    let p=pi[e]
    for(const row of path) {
      row[e]=Number(draw()<p)
      p=pi[e]+h*(row[e]-pi[e])
    }
  })
  const score=(t,pair)=>path[t][pair[0]]+path[t][pair[1]]
  let earned=0
  const model=[], beliefs=[]
  cover.forEach((pair,k)=>{
    const first=k*(q+1), end=first+q
    for(let t=first;t<=end;t++) earned+=score(t,pair)
    for(const e of pair) {
      const count=[0,0], wins=[0,0]
      for(let t=first;t<end;t++) {
        const s=path[t][e]
        count[s]++
        wins[s]+=path[t+1][e]
      }
      model[e]=fit(...count.map((n,i)=>n?wins[i]/n:.5))
      const [p,z]=model[e]
      beliefs[e]=p+(path[end][e]-p)*z**(start-end)
    }
  })
  const waits=plan(model,T), retained=edges.filter(e=>isFinite(waits[e]))
  const good=edges.map(()=>false), last=edges.map(()=>-T)
  let cursor=0, bpm=earned, myopic=earned, cyclic=0
  for(let t=0;t<T;t++) {
    cyclic+=score(t,cover[t%3])
    if(t<start) continue
    const value=([a,b])=>beliefs[a]+beliefs[b]
    const greedy=pairs.reduce((a,b)=>value(a)>=value(b)?a:b)
    myopic+=score(t,greedy)
    for(const e of greedy) beliefs[e]=path[t][e]
    model.forEach(([p,z],e)=>{beliefs[e]=p+z*(beliefs[e]-p)})
    let chosen=[]
    if(cursor<retained.length) {
      const e=retained[cursor]
      chosen.push(e)
      if(!path[t][e]) cursor++
    } else {
      chosen=edges.filter(e=>good[e])
      const ready=retained.filter(e=>!good[e]&&t-last[e]>=waits[e])
      while(ready.length) {
        const [e]=ready.splice(Math.floor(order()*ready.length),1)
        if(chosen.every(f=>Math.floor(f/3)!==Math.floor(e/3)&&f%3!==e%3)) chosen.push(e)
      }
    }
    // Only designated edges inform the policy. Fill unused slots for reward.
    for(const e of chosen) {last[e]=t; good[e]=Boolean(path[t][e])}
    const full=chosen.slice()
    for(const i of [0,1]) if(!full.some(e=>Math.floor(e/3)===i))
      full.push(3*i+[0,1,2].find(j=>full.every(e=>e%3!==j)))
    bpm+=score(t,full)
  }
  return [bpm/T,myopic/T,cyclic/T]
}
