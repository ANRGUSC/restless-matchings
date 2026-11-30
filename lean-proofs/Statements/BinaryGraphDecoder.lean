import Statements.BinaryPriceDecoder
import Statements.ExactPriceRun

namespace RestlessMatchings.CorrectedPricing
open Planning.BPMRuntime
open scoped BigOperators

def decodeVertices {w} (one four grid cap : Word w) :
    List (Word w) → List (Option (PricePair w)) × ℕ
  | [] => ([],1)
  | a::as =>
    let (v,c) := binaryDecode one four a grid cap
    let (vs,d) := decodeVertices one four grid cap as
    (v::vs,c+d+2*w+2)

/-- Decode the actual successful loop output. The common dyadic numerator
and denominator need no preliminary rational normalization. -/
def BinaryGraphDecoder : Prop :=
  ∀ (n e Δ J B : ℕ), let w := 4*B+4
    ∀ (one four grid cap : Word w) (a : Fin n → Word w)
      (M : Fin n → Fin e → ℚ) (oracle : Fin e → ℚ → ℚ) (F : Fin e → ℝ → ℝ) (p : Fin n → ℚ),
      one.value=1 → four.value=4 → cap.value=J → 0<grid.value → grid.value ≤ 2^B →
      J ≤ 2^B → (∀ i, (a i).value ≤ 2^B) → 0<n → 0<J →
      (∀ i j, 0 ≤ M i j) → (∀ i, ∑ j, M i j ≤ Δ) → (∀ j, ∑ i, M i j = 2) →
      (∀ j c, 0 ≤ c → 0 ≤ F j c ∧ F j c ≤ 1) →
      (∀ j l h, 0 ≤ l → l ≤ h → 0 ≤ F j l-F j h ∧ F j l-F j h ≤ h-l) →
      (∀ j q, (oracle j q : ℝ) = F j q) → (∀ i, 0 ≤ p i) → (∀ i, (p i).den ≤ J) →
      (∀ i, (p i:ℝ) = localBudget (fun v j => (M v j:ℝ)) F (fun v => (p v:ℝ)) i) →
      priceRun M oracle Δ (4*J^2) = some (Vector.ofFn fun i => ((a i).value:ℚ)/grid.value) →
      let out := decodeVertices one four grid cap (List.ofFn a)
      let fuel := 2*w+1
      let primitive := 2*w+1+w*(20*w+4)+(13*w+2)
      out.1.map (Option.map (prefixValue ∘ prefixNumbers)) = List.ofFn (fun i => some (p i)) ∧
        out.2 ≤ 1+n*(6+2*primitive+fuel*(prefixStageCost w fuel+10*primitive+6)+2*w)

end RestlessMatchings.CorrectedPricing
