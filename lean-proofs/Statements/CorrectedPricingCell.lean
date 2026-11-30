import Statements.CorrectedPricing
import Statements.Balance

namespace RestlessMatchings.CorrectedPricing

open Matrix
open scoped BigOperators
noncomputable section

/-- Clearing the common denominator of the slopes and intercepts gives
an integer system on the chosen active cell. Its dimension, the maximum
degree, and the common denominator bound all reduced price denominators. -/
def ActiveCellPriceRecovery : Prop :=
  ∀ (n e Z Δ : ℕ) (M : Matrix (Fin n) (Fin e) ℤ)
    (a s : Fin e → ℤ) (F : Fin e → ℝ → ℝ) (p : Fin n → ℝ),
    0 < Z → (∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) → (∀ i, ∑ j, M i j ≤ (Δ:ℤ)) →
    (∀ j, 0 ≤ s j ∧ s j ≤ (Z:ℤ)) →
    let m := M.map (Int.cast : ℤ → ℝ)
    (∀ i, p i = localBudget m F p i) →
    (∀ j, F j (endpointPrice m p j) =
      ((a j:ℝ) - (s j:ℝ) * endpointPrice m p j)/Z) →
    let J := (n * (Z*(1+Δ)))^n
    ∀ i, ∃ q : ℚ, (q:ℝ) = p i ∧ q.den ≤ J ∧
      ∀ x : ℝ, |x-p i| ≤ 1/(4*(J:ℝ)^2) →
        (∃ k : ℕ, q = x.convergent k) ∧
        ∀ q' : ℚ, q'.den ≤ J → |x-q'| ≤ 1/(4*(J:ℝ)^2) → q'=q

end
end RestlessMatchings.CorrectedPricing
