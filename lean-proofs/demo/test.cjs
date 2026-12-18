// Run with node lean-proofs/demo/test.cjs from the repository root.
const assert = require("node:assert/strict")
const vm = require("node:vm")
const fs = require("node:fs")
const model = {}
vm.runInNewContext(fs.readFileSync(__dirname+"/model.js","utf8"),model)
for(let i=0;i<=50;i++) for(let j=0;j<=50;j++) {
  const a=i/50,b=j/50
  const [p,h]=model.fit(a,b)
  const x=p*(1-h),y=x+h
  assert(x>=.002-1e-12 && y<=.998+1e-12 && h>=0 && h<=.96+1e-12)
  // Necessary lower bounds on every feasible fit from box and slope constraints.
  const minimum=Math.max(0,.002-Math.min(a,b),Math.max(a,b)-.998,(a-b)/2,(b-a-.96)/2)
  assert(Math.abs(Math.max(Math.abs(x-a),Math.abs(y-b))-minimum)<1e-12)
}
for(const slots of [256,1024,4096]) for(const persistence of [0,.5,.85,.94]) {
  for(let seed=781;seed<813;seed++) {
    const scores=model.trial(slots,persistence,seed)
    assert(scores.length===3 && scores.every(x=>x>=0 && x<=2 && Number.isInteger(x*slots)))
    if(seed===781) assert.deepEqual(scores,model.trial(slots,persistence,seed))
  }
}
console.log('2,601 fits and 384 trials passed')
