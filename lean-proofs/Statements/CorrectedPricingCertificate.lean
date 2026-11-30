import Statements.CorrectedPricingCell
import Statements.CorrectedPricingEncoding
import Statements.CorrectedPricingIteration

namespace RestlessMatchings.CorrectedPricing
open Matrix
open scoped BigOperators
noncomputable section

/-- U is the standard-form basis matrix of each chosen optimal local
occupation vertex, with rational data cleared to integers. Only designated
occupation coordinates count towards activation mass; slack columns may be
omitted by the map col. The estimate J uses the input dimension and entry
bounds, without requiring the algorithm to enumerate these bases. -/
def OccupationBasisPrices : Prop :=
  ∀ (n e d A R Δ : ℕ) (M : Matrix (Fin n) (Fin e) ℤ)
    (U : Fin e → Matrix (Fin d) (Fin d) ℤ) (b : Fin e → Fin d → ℤ)
    (vertex : Fin e → Fin d → ℝ)
    (I : Fin e → Type) [∀ j, Fintype (I j)] (col : ∀ j, I j → Option (Fin d))
    (reward : ∀ j, I j → ℚ) (F : Fin e → ℝ → ℝ) (p : Fin n → ℝ),
    0 < R → (∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) → (∀ i, ∑ j, M i j ≤ (Δ:ℤ)) →
    (∀ j, (U j).det ≠ 0) → (∀ j k l, ((U j) k l).natAbs ≤ A) →
    (∀ j, (U j).map (Int.cast : ℤ → ℝ) *ᵥ (vertex j) = fun l => (b j l:ℝ)) →
    (∀ j k, (reward j k).den ∣ R) →
    let occ := fun j k => (col j k).elim 0 (vertex j)
    let m := M.map (Int.cast : ℤ → ℝ)
    (∀ j, 0 ≤ ∑ k, occ j k ∧ ∑ k, occ j k ≤ 1) →
    (∀ i, p i = localBudget m F p i) →
    (∀ j, F j (endpointPrice m p j) =
      ∑ k, ((reward j k:ℝ) - endpointPrice m p j)*occ j k) →
    let J := (n*(R*((d*A)^d)^e*(1+Δ)))^n
    ∀ i, ∃ q : ℚ, (q:ℝ) = p i ∧ q.den ≤ J

/-- Checked computational lemmas for the corrected price appendix. The
certificate concerns correctness and sizes. A bit-cost theorem for the
actual LP and continued-fraction programs is a separate obligation. -/
def CorrectedPriceAppendix : Prop :=
  IntegerPriceSystem ∧ ExactPriceReconstruction ∧ ActiveCellEncoding ∧
  ActiveCellPriceRecovery ∧ OccupationBasisPrices ∧ RoundedExactPriceRecovery

end
end RestlessMatchings.CorrectedPricing
