import Statements.BinaryPricePrefixes

namespace RestlessMatchings.CorrectedPricing
open Planning.BPMRuntime

/-- Addition of nonnegative fractions without cancellation, using a common
product denominator for this vertex and this iteration only. -/
def sumEdgeWords {w : ℕ} (zero one : Word w) : List (PricePair w) → PricePair w × ℕ
  | [] => ((zero,one),1)
  | (u,v)::edges =>
    let ((n,d),cost) := sumEdgeWords zero one edges
    let (x,c₁) := u.times d
    let (y,c₂) := n.times v
    let (num,c₃) := x.plus y
    let (den,c₄) := v.times d
    ((num,den),cost+c₁+c₂+c₃+c₄+3)

/-- One dyadic coordinate update. The input price is a/grid. An exact
integer division rounds the new coordinate down to the same grid. -/
def updatePriceWord {w : ℕ} (zero one L grid a : Word w)
    (edges : List (PricePair w)) : Word w × ℕ :=
  let ((num,den),cost) := sumEdgeWords zero one edges
  let (l,c₁) := L.minus one
  let (prev,c₂) := l.times a
  let (left,c₃) := prev.times den
  let (right,c₄) := grid.times num
  let (top,c₅) := left.plus right
  let (bottom,c₆) := L.times den
  let (next,_,c₇) := Word.divModWord bottom top
  (next,cost+c₁+c₂+c₃+c₄+c₅+c₆+c₇+5)

def BinaryPriceUpdate : Prop :=
  ∀ (B m : ℕ), let w := (m+4)*(B+1)+2
    ∀ (zero one L grid a : Word w) (edges : List (PricePair w)), edges.length ≤ m →
    zero.value=0 → one.value=1 → 0 < L.value → L.value ≤ 2^B →
    0 < grid.value → grid.value ≤ 2^B → a.value ≤ 2^B →
    (∀ p ∈ edges, 0 < p.2.value ∧ p.1.value ≤ p.2.value ∧ p.2.value ≤ 2^B) →
    let x := (a.value:ℚ)/grid.value
    let budget := (edges.map (prefixValue ∘ prefixNumbers)).sum
    let step := max (x-(x-budget)/L.value) 0
    let out := updatePriceWord zero one L grid a edges
    let primitive := 2*w+1+w*(20*w+4)+(13*w+2)
    out.1.value = ⌊step*grid.value⌋₊ ∧
      out.2 ≤ 6 + m*(4*primitive+3) + 6*primitive + (2*w+2+w*(23*w+7))

end RestlessMatchings.CorrectedPricing
