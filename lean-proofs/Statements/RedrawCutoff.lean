import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace RestlessMatchings

/-- The smallest positive cutoff attaining prediction tail 1/T has the
    logarithmic age budget in the efficient-redraw theorem. -/
def RedrawCutoff : Prop :=
  ∀ (ρ : ℝ) (T : ℕ), 0 ≤ ρ → ρ < 1 → 1 ≤ T →
    ∃ D : ℕ, 1 ≤ D ∧ ρ ^ D ≤ 1 / (T : ℝ) ∧
      (∀ d : ℕ, 1 ≤ d → ρ ^ d ≤ 1 / (T : ℝ) → D ≤ d) ∧
      (D : ℝ) ≤ 1 + (1 - ρ)⁻¹ * Real.log T

end RestlessMatchings
