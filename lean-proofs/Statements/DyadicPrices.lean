import Statements.RoundedPrices
import Mathlib.Data.Nat.Log

namespace RestlessMatchings
open scoped BigOperators
noncomputable section

def priceBits (L : ℝ) (N : ℕ) (ξ : ℝ) : ℕ :=
  Nat.clog 2 ⌈2*L^2*N/ξ⌉₊

/-- The price iteration uses the same dyadic grid at every step. Numerators
are bounded by the maximum degree times the grid denominator. -/
def DyadicPrices : Prop :=
  ∀ (N : ℕ) (E : Type) [Fintype E] (M : Fin N → E → ℝ) (F : E → ℝ → ℝ)
    (Δ ξ : ℝ), 0 < N → 0 ≤ Δ → 0 < ξ →
    (∀ v e, 0 ≤ M v e) → (∀ v, ∑ e, M v e ≤ Δ) → (∀ e, ∑ v, M v e = 2) →
    (∀ e a, 0 ≤ a → 0 ≤ F e a ∧ F e a ≤ 1) →
    (∀ e a b, 0 ≤ a → a ≤ b → 0 ≤ F e a-F e b ∧ F e a-F e b ≤ b-a) →
    let L := 1+2*Δ
    let den := 2^(priceBits L N ξ)
    let p := roundedPrices M F L den
    (∀ j v, ∃ a : ℕ, (a:ℝ) ≤ Δ*den ∧ p j v = a/(den:ℝ)) ∧
    ∃ k : ℕ, (k:ℝ) ≤ 1+L*Real.log (⌈2*L*N*Δ/ξ⌉₊+1:ℕ) ∧
      (∑ v, |p k v-localBudget M F (p k) v|) ≤ ξ

end
end RestlessMatchings
