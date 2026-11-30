import Statements.BinaryPricePrefixes
import Statements.BPMRuntimePolicy

namespace RestlessMatchings.CorrectedPricing
open Planning.BPMRuntime

/-- Test the approximation radius by cross multiplication. All comparisons
are unsigned, including the two sides of the absolute-value test. -/
def acceptPrice {w} (a b J scale : Word w) (p : PricePair w) : Bool × ℕ :=
  let (left,c₁) := a.times p.2
  let (right,c₂) := b.times p.1
  let (l,c₃) := scale.times left
  let (r,c₄) := scale.times right
  let (margin,c₅) := b.times p.2
  let (lo,c₆) := l.plus margin
  let (hi,c₇) := r.plus margin
  let (small,c₈) := J.atLeast p.2
  let (upper,c₉) := hi.atLeast l
  let (lower,c₁₀) := lo.atLeast r
  (small && upper && lower,c₁+c₂+c₃+c₄+c₅+c₆+c₇+c₈+c₉+c₁₀+4)

def choosePrice {w} (a b J scale : Word w) : List (PricePair w) → Option (PricePair w) × ℕ
  | [] => (none,1)
  | p::ps =>
    let (ok,cost) := acceptPrice a b J scale p
    if ok then (some p,cost+2) else
      let (out,rest) := choosePrice a b J scale ps
      (out,cost+rest+2)

/-- The binary program returns a numerator/denominator pair. Divisions,
products, additions and comparisons in the computation use Boolean cells. -/
def binaryDecode {w} (one four a b J : Word w) : Option (PricePair w) × ℕ :=
  let (sq,s₁) := J.times J
  let (scale,s₂) := four.times sq
  let (prefixes,c₁) := wordPrefixes one (2*w+1) a b
  let (answer,c₂) := choosePrice a b J scale prefixes
  (answer,s₁+s₂+c₁+c₂+2)

def BinaryPriceDecoder : Prop :=
  ∀ (B : ℕ), let w := 4*B+4
    ∀ (one four a b J : Word w), one.value=1 → four.value=4 →
    a.value ≤ 2^B → b.value ≤ 2^B → J.value ≤ 2^B → 0 < b.value →
    ∀ p : ℚ, p.den ≤ J.value → |(a.value:ℚ)/b.value-p| ≤ 1/(4*(J.value:ℚ)^2) →
      let answer := binaryDecode one four a b J
      let fuel := 2*w+1
      let primitive := 2*w+1+w*(20*w+4)+(13*w+2)
      answer.1.map (prefixValue ∘ prefixNumbers) = some p ∧
      answer.2 ≤ 4+2*primitive + fuel*(prefixStageCost w fuel + 10*primitive+6)

end RestlessMatchings.CorrectedPricing
