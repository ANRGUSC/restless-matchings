import Statements.RedrawRuntimePolicy

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM Estimation RedrawFit

/-- The statistical guarantee applies to any fixed schedule obeying the
fitted local rules and the positive age-one condition, including greedy
schedules with a prescribed deterministic edge order. -/
def CorrectedRewardForSchedule : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n) (D : ℕ) (p₀ ρ : ℚ),
    0 < D → 0 < p₀ → 0 ≤ ρ → ρ < 1 →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (S : Edge m n → Type)
      [∀ e,Fintype (S e)] [∀ e,Nonempty (S e)] [∀ e,DecidableEq (S e)],
      (∀ e, Fintype.card (S e) ≤ D) →
      ∀ (r : (e : Edge m n) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (T : ℕ), 0 < T →
      ∀ c : ℕ, ((ρ:ℝ)^c ≤ (T:ℝ)⁻¹) →
      ∀ fitAt : (e : Edge m n) → (S e → S e → ℚ) → Fit (S e) ρ p₀,
      (∀ e a θ w, Regular ρ p₀ θ (w : S e → ℝ) →
        maxTV a ((fitAt e a).persistence:ℝ) (fun j => ((fitAt e a).weights j:ℝ)) ≤ maxTV a θ w) →
      ∀ make : (u : (e : Edge m n) → Fit (S e) ρ p₀) →
        FittedSchedule (fittedChannels (fun e => (u e).law) r hr c) (p₀:ℝ) (T:ℝ)⁻¹,
      (∀ u e, 0 < (make u).price.w e → ∀ i, 0 < (make u).price.factor e i 1) →
      let q := cubicCover n T
      let fit := fun (hist : Data S q) e => fitAt e (uniformEmpirical (hist e).1 q (hist e).2)
      ∀ (P : Kernel S) (θ : Edge m n → ℝ) (w : (e : Edge m n) → S e → ℝ),
        (∀ e, Regular ρ p₀ (θ e) (w e)) →
        (∀ e i j, probability (P e i) (· = j) = entry (θ e) (w e) i j) →
        ∀ (prior : (e : Edge m n) → Law (S e))
          (v : Horizon.Optimum (CCM.horizonModel (informationModel (design prior r) P))),
        v.value T (fun _ => .unseen 0)/3 -
          correctedReward hmn P prior r hr T q c fit (fun hist => make (fit hist)) ≤ C₀*correctedGrowth T

end RestlessMatchings.RedrawRegret
