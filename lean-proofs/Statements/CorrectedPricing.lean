import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.DiophantineApproximation.Basic

namespace RestlessMatchings.CorrectedPricing

noncomputable section
open Matrix

/-- The determinant bound applies both to local occupation bases and to
the integer balance system on an active collection of occupation vertices. -/
def IntegerPriceSystem : Prop :=
  ∀ (n B : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ),
    (∀ i j, (A i j).natAbs ≤ B) → A.det ≠ 0 →
    let J := (n * B)^n
    A.det.natAbs ≤ J ∧ ∀ (x : Fin n → ℝ),
      (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = (fun i => (b i : ℝ)) →
      ∀ i, ∃ q : ℚ, (q : ℝ) = x i ∧ q.den ∣ A.det.natAbs ∧ q.den ≤ J

/-- At the precision specified in the corrected appendix, the desired
price is a continued-fraction convergent and the only nearby rational
with denominator bounded by J. -/
def ExactPriceReconstruction : Prop :=
  ∀ (J : ℕ) (x : ℝ) (p : ℚ), p.den ≤ J → |x-p| ≤ 1/(4*(J : ℝ)^2) →
    (∃ k : ℕ, p = x.convergent k) ∧
      (∀ q : ℚ, q.den ≤ J → |x-q| ≤ 1/(4*(J : ℝ)^2) → q=p)

end
end RestlessMatchings.CorrectedPricing
