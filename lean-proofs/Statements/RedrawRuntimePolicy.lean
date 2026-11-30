import Statements.CorrectedRedraw

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM Estimation RedrawFit

/-- Fix both data-dependent routines before the true channel and prior.
The planner fields describe the very schedule that is deployed. -/
structure LearnerRoutines {m n : ℕ} (S : Edge m n → Type) [∀ e,Fintype (S e)]
    [∀ e,Nonempty (S e)] [∀ e,DecidableEq (S e)] (ρ p₀ : ℚ)
    (r : (e : Edge m n) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (c T : ℕ) where
  fitAt : (e : Edge m n) → (S e → S e → ℚ) → Fit (S e) ρ p₀
  nearest : ∀ e a θ w, Regular ρ p₀ θ (w : S e → ℝ) →
    maxTV a ((fitAt e a).persistence:ℝ) (fun j => ((fitAt e a).weights j:ℝ)) ≤ maxTV a θ w
  schedule : (u : (e : Edge m n) → Fit (S e) ρ p₀) →
    FittedSchedule (fittedChannels (fun e => (u e).law) r hr c) (p₀:ℝ) (T:ℝ)⁻¹
  ageOne : ∀ u e, 0 < (schedule u).price.w e → ∀ x, 0 < (schedule u).price.factor e x 1
  greedy : ∀ u, ImplementsGreedy (schedule u).selector

def LearnerRoutines.fitRows {m n : ℕ} {S : Edge m n → Type} [∀ e,Fintype (S e)]
    [∀ e,Nonempty (S e)] [∀ e,DecidableEq (S e)] {ρ p₀ : ℚ}
    {r : (e : Edge m n) → S e → ℝ} {hr : ∀ e, UnitTest (r e)} {c T q : ℕ}
    (routines : LearnerRoutines S ρ p₀ r hr c T) (ω : Data S q) (e : Edge m n) :
    Fit (S e) ρ p₀ :=
  routines.fitAt e (uniformEmpirical (ω e).1 q (ω e).2)

/-- The corrected regret bound uniformly covers each fixed certified fitter
and price/scheduling routine; the policy in the reward is that same pair.
The constant is chosen before the routines, data, horizon and true model. -/
def CorrectedImplementedReward : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n) (D : ℕ) (p₀ ρ : ℚ),
    0 < D → 0 < p₀ → 0 ≤ ρ → ρ < 1 →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (S : Edge m n → Type)
      [∀ e,Fintype (S e)] [∀ e,Nonempty (S e)] [∀ e,DecidableEq (S e)],
      (∀ e, Fintype.card (S e) ≤ D) →
      ∀ (r : (e : Edge m n) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (T : ℕ), 0 < T →
      ∀ c : ℕ, ((ρ:ℝ)^c ≤ (T:ℝ)⁻¹) → ∀ routines : LearnerRoutines S ρ p₀ r hr c T,
      let q := cubicCover n T
      ∀ (P : Kernel S) (θ : Edge m n → ℝ) (w : (e : Edge m n) → S e → ℝ),
        (∀ e, Regular ρ p₀ (θ e) (w e)) →
        (∀ e i j, probability (P e i) (· = j) = entry (θ e) (w e) i j) →
        ∀ (prior : (e : Edge m n) → Law (S e))
          (v : Horizon.Optimum (CCM.horizonModel (informationModel (design prior r) P))),
        v.value T (fun _ => .unseen 0)/3 -
          correctedReward hmn P prior r hr T q c routines.fitRows
            (fun ω => routines.schedule (routines.fitRows ω)) ≤ C₀*correctedGrowth T

end RestlessMatchings.RedrawRegret
