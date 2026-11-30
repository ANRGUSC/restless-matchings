import Statements.UniformRedraw
import Mathlib.Analysis.Asymptotics.Defs

namespace RestlessMatchings.RedrawRegret
open Filter Asymptotics MainRegret
noncomputable section

def redrawGrowth (T : ℕ) : ℝ := (T:ℝ)^(2/3:ℝ)*(Real.log T)^(1/3:ℝ)

/-- For fixed graph, state-size, and regularity parameters the proposed cover
eventually fits the horizon, and its explicit regret upper bound has the
paper's logarithmic correction to the two-thirds power. -/
def RedrawAsymptotics : Prop :=
  ∀ (m n D : ℕ) (p₀ ρ : ℝ), 0 < m → 0 < n → 0 < D → 0 < p₀ → 0 ≤ ρ → ρ < 1 →
    (∀ᶠ T : ℕ in atTop, n*(redrawQ m n D T p₀ ρ+1) ≤ T) ∧
    (fun T : ℕ => redrawRate m n D T p₀ ρ) =O[atTop] redrawGrowth

def PersistentRedrawStatisticalTheorem : Prop := UniformPersistentRedraw ∧ RedrawAsymptotics

end
end RestlessMatchings.RedrawRegret
