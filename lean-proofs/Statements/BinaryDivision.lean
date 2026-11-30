import Statements.BPMRuntimeBinary

namespace RestlessMatchings.Planning.BPMRuntime.Word

/-- Restoring binary long division. One extra bit in the divisor lane
holds the shifted partial remainder. The carry out of subtraction chooses
the quotient bit. The third result counts Boolean and list-cell operations. -/
def divModWord {w : ℕ} (d : Word w) : {n : ℕ} → Word n → Word n × Word w × ℕ
  | _, nil => (nil,zero w,2*w+2)
  | _, cons b xs =>
    let (q,r,spent) := divModWord d xs
    let (shifted,_,first) := ripple r r b
    let (diff,take,second) := ripple shifted d.invert true
    (cons take q,if take then diff else shifted,spent+first+second+3*w+5)

def BinaryDivision : Prop :=
  ∀ (n w : ℕ) (x : Word n) (d : Word w), 0 < d.value → 2*d.value ≤ 2^w →
    let (q,r,cost) := divModWord d x
    q.value = x.value/d.value ∧ r.value = x.value%d.value ∧
      cost = 2*w+2+n*(23*w+7)

end RestlessMatchings.Planning.BPMRuntime.Word
