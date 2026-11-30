import Statements.BinaryPriceUpdate
import Statements.BPMRuntimePolicy

namespace RestlessMatchings.CorrectedPricing
open Planning.BPMRuntime

abbrev ResidualInputs (w : ℕ) := PricePair w × PricePair w

/-- Absolute difference divided by H, using cross products and unsigned
subtraction. Scaling by H makes all summands lie in the unit interval. -/
def residualWord {w} (H : Word w) (p : ResidualInputs w) : PricePair w × ℕ :=
  let (a,c₁) := p.1.1.times p.2.2
  let (b,c₂) := p.2.1.times p.1.2
  let (ge,c₃) := a.atLeast b
  let (num,c₄) := if ge then a.minus b else b.minus a
  let (d,c₅) := p.1.2.times p.2.2
  let (den,c₆) := H.times d
  ((num,den),c₁+c₂+c₃+c₄+c₅+c₆+3)

def residualRows {w} (H : Word w) : List (ResidualInputs w) → List (PricePair w) × ℕ
  | [] => ([],1)
  | p::ps =>
    let (cell,c₁) := residualWord H p
    let (tail,c₂) := residualRows H ps
    (cell::tail,c₁+c₂+2)

def residualPass {w} (zero one H u : Word w) (ps : List (ResidualInputs w)) : Bool × ℕ :=
  let (rows,c₁) := residualRows H ps
  let ((num,den),c₂) := sumEdgeWords zero one rows
  let (scale,c₃) := H.times u
  let (lhs,c₄) := scale.times num
  let (ok,c₅) := den.atLeast lhs
  (ok,c₁+c₂+c₃+c₄+c₅+4)

def residualValue {w} (p : ResidualInputs w) : ℚ :=
  |prefixValue (prefixNumbers p.1)-prefixValue (prefixNumbers p.2)|

def BinaryPriceResidual : Prop :=
  ∀ (B m : ℕ), let w := (m+3)*(3*B+1)+3
    ∀ (zero one H u : Word w) (ps : List (ResidualInputs w)), ps.length ≤ m →
    zero.value=0 → one.value=1 → H.value=2^B → 0 < u.value → u.value ≤ 2^B →
    (∀ p ∈ ps, ∀ f ∈ [p.1,p.2], 0 < f.2.value ∧ f.1.value ≤ 2^B ∧ f.2.value ≤ 2^B) →
    let primitive := 2*w+1+w*(20*w+4)+(13*w+2)
    (residualPass zero one H u ps).1 = decide ((ps.map residualValue).sum ≤ 1/(u.value:ℚ)) ∧
    (residualPass zero one H u ps).2 ≤ 6+m*(10*primitive+8)+3*primitive

end RestlessMatchings.CorrectedPricing
