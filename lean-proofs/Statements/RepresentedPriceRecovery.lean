import Statements.OccupationPrice
import Statements.EdgeOccupationBasis
import Statements.CorrectedPricingCell

namespace RestlessMatchings.CorrectedPricing
open Matrix LocalPlanner Planning Planning.BPM
open scoped BigOperators
noncomputable section

/-- All four parameters in this denominator estimate are computed from
the instance: vertex count and degree bound, largest number of local
flow/time rows, maximum absolute cleared coefficient, and reward data. -/
def representedPriceBound {e : ℕ} {S D : Fin e → Type}
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Fintype (D j)]
    (n Δ : ℕ) (age : ∀ j, D j → ℕ) (P : ∀ j, S j → D j → S j → ℚ)
    (reward : ∀ j, S j → ℚ) : ℕ :=
  let d := max 1 (Finset.univ.sup (fun j => Fintype.card (S j)+1))
  let A := max 1 (Finset.univ.sup (fun j => Finset.univ.sup (fun i => Finset.univ.sup
    (fun k => ((clearedOccupation (age j) (P j)) i k).natAbs))))
  let R := ∏ j, ∏ i, (reward j i).den
  (n*(R*((d*A)^d)^e*(1+Δ)))^n

/-- For represented rational endpoint rows and rewards, every nonnegative
balanced price vector has coordinates recoverable at the stated input-only
precision. No active vertices, determinants, their denominators, or
finite occupation optimizer are supplied to this theorem. -/
def RepresentedPriceRecovery : Prop :=
  ∀ (n e Δ : ℕ) (M : Matrix (Fin n) (Fin e) ℤ) (S D : Fin e → Type)
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Nonempty (S j)] [∀ j, Fintype (D j)]
    (K : ∀ j, ThresholdData (S j) (D j)) (ch : Channels (Fin e) S)
    (P : ∀ j, S j → D j → S j → ℚ) (reward : ∀ j, S j → ℚ),
    Represents K ch → (∀ j i t k, (P j i t k:ℝ) = plannerEntry (K j) i ((K j).age t) k) →
    (∀ j i, (reward j i:ℝ) = (K j).reward i) →
    (∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) → (∀ i, ∑ j, M i j ≤ (Δ:ℤ)) →
    let m := M.map (Int.cast : ℤ → ℝ)
    let J := representedPriceBound n Δ (fun j => (K j).age) P reward
    ∀ (p : Fin n → ℝ) (w : Fin e → ℝ), (∀ i, 0 ≤ p i) →
      (∀ i, p i = ∑ j, m i j*w j) →
      (∀ j, (K j).Minimizes (endpointPrice m p j) (w j)) →
      ∀ i, ∃ q : ℚ, (q:ℝ) = p i ∧ q.den ≤ J ∧
        ∀ x : ℝ, |x-p i| ≤ 1/(4*(J:ℝ)^2) →
          (∃ k : ℕ, q = x.convergent k) ∧
          ∀ y : ℚ, y.den ≤ J → |x-y| ≤ 1/(4*(J:ℝ)^2) → y=q

end
end RestlessMatchings.CorrectedPricing
