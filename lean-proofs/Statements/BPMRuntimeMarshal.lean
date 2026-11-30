import Statements.BPMRuntimeMatrixCost

namespace RestlessMatchings.Planning.BPMRuntime

def signedParts {w} (high : Word w) (a : EncodedFraction w) : (Bool × Word w × Word w) × ℕ :=
  let (neg,test) := a.num.atLeast high
  let (mag,sub) := if neg then (Word.zero w).minus a.num else (a.num,0)
  ((neg,mag,a.den),test+sub+2*w+4)

def signedInteger {w} (a : Bool × Word w × Word w) : ℤ :=
  if a.1 then -(a.2.1.value:ℤ) else a.2.1.value

end RestlessMatchings.Planning.BPMRuntime
