import Statements.OccupationEncoding
import Statements.CorrectedPricingBasis

namespace RestlessMatchings.LocalPlanner
open Matrix CorrectedPricing
open scoped BigOperators
noncomputable section

/-- Clear each row of the actual edge occupation matrix, including its
flow or time right-hand side. -/
def clearedOccupation {S D : Type} [Fintype S] [Fintype D] [DecidableEq S]
    (age : D → ℕ) (P : S → D → S → ℚ) : Matrix (Option S) (Option (S×D)) ℤ :=
  fun i j =>
    let A := occupationMatrix age P
    let z := (occupationRhs i).den * ∏ l, (A i l).den
    clearCoeff z (A i j)

/-- The finite local occupation LP attains its supremum, even at an
irrational activation price. All play coordinates of one optimal
occupation share a denominator given by a minor of its own integer
constraint matrix. The idle point supplies feasibility. -/
def EdgeOccupationBasis : Prop :=
  ∀ (S D : Type) [Fintype S] [Fintype D] [DecidableEq S]
    (age : D → ℕ) (P : S → D → S → ℚ) (r : S → ℝ) (price : ℝ) (B : ℕ),
    (∀ t, 1 ≤ age t) → (∀ i j, ((clearedOccupation age P) i j).natAbs ≤ B) →
    let p := fun i t j => (P i t j:ℝ)
    ∃ (y : Occupation age p) (x : S → D → ℚ),
      (∀ i t, (x i t:ℝ) = y.plays i t) ∧
      rewardRate r y - price*playMass y = excessValue age p r price ∧
      0 ≤ playMass y ∧ playMass y ≤ 1 ∧
      ∃ (k : ℕ) (row : Fin k ↪ Option S) (col : Fin k ↪ Option (S×D)),
        k ≤ Fintype.card S + 1 ∧ k ≤ Fintype.card S * Fintype.card D + 1 ∧
        let minor := (clearedOccupation age P).submatrix row col
        minor.det ≠ 0 ∧ minor.det.natAbs ≤ (k*B)^k ∧
        ∀ i t, (x i t).den ∣ minor.det.natAbs

end
end RestlessMatchings.LocalPlanner
