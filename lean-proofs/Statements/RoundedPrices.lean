import Statements.Balance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace RestlessMatchings
open scoped BigOperators
noncomputable section

/-- A downward grid rounding on nonnegative prices, at an integer denominator
chosen by the caller. Powers of two give the manuscript's dyadic iterates. -/
def gridPrice (den : ℕ) (x : ℝ) : ℝ := (⌊x*den⌋₊ : ℝ)/den

def roundedPrices {V E : Type} [Fintype V] [Fintype E]
    (M : V → E → ℝ) (F : E → ℝ → ℝ) (L : ℝ) (den : ℕ) : ℕ → V → ℝ
  | 0 => fun _ => 0
  | k+1 => fun v => gridPrice den (priceStep M F L (roundedPrices M F L den k) v)

/-- An explicit iteration and rounding budget yielding the actual total
vertex imbalance bound, including absolute precision 1/T. -/
def RoundedPriceResidual : Prop :=
  ∀ (N : ℕ) (E : Type) [Fintype E] (M : Fin N → E → ℝ) (F : E → ℝ → ℝ)
    (Δ ξ : ℝ) (den : ℕ), 0 < N → 0 ≤ Δ → 0 < ξ → 0 < den →
    (∀ v e, 0 ≤ M v e) → (∀ v, ∑ e, M v e ≤ Δ) → (∀ e, ∑ v, M v e = 2) →
    (∀ e a, 0 ≤ a → 0 ≤ F e a ∧ F e a ≤ 1) →
    (∀ e a b, 0 ≤ a → a ≤ b → 0 ≤ F e a-F e b ∧ F e a-F e b ≤ b-a) →
    let L := 1+2*Δ
    1/(den:ℝ) ≤ ξ/(2*L^2*N) →
    let t := ⌈2*L*N*Δ/ξ⌉₊ + 1
    ∃ k : ℕ, (k:ℝ) ≤ 1 + L * Real.log t ∧
      let p := roundedPrices M F L den k
      (∑ v, |p v-localBudget M F p v|) ≤ ξ

end
end RestlessMatchings
