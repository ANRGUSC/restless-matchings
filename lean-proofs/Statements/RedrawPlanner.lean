import Statements.RedrawFit
import Statements.RedrawScheduleRegret

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction

/-- Every rational fitted persistent-redraw model yields a finite-price
schedule at the requested absolute residual, with a positive age-one
departure factor for every retained state. -/
def FittedPlannerExistence : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Edge m n → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)] [∀ e, DecidableEq (S e)]
    {ρ p₀ : ℚ} (fit : (e : Edge m n) → RedrawFit.Fit (S e) ρ p₀)
    (r : (e : Edge m n) → S e → ℝ) (hr : ∀ e, UnitTest (r e))
    (c : ℕ), 1 ≤ c → ρ < 1 → 0 < p₀ → ∀ ξ : ℝ, 0 < ξ →
    ∃ f : FittedSchedule (fittedChannels (fun e => (fit e).law) r hr c) (p₀:ℝ) ξ,
      ∀ e, 0 < f.price.w e → ∀ x, 0 < f.price.factor e x 1

end RestlessMatchings.RedrawRegret
