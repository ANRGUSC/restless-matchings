import Statements.CorrectedRedraw

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM Estimation RedrawFit
noncomputable section

def RealRedrawBounds {S : Type} [Fintype S] [DecidableEq S] (ρ p₀ θ : ℝ) (w : S → ℝ) : Prop :=
  0 ≤ θ ∧ θ ≤ ρ ∧ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1-θ ∧ ∀ i j, p₀ ≤ entry θ w i j

/-- Real regularity bounds may be rounded outwards once, before choosing
the learner, to supply rational fitting constraints. This states the
statistical conclusion separately from any executable input encoding. -/
def CorrectedRedrawRealBounds : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n) (D : ℕ) (p₀ ρ : ℝ),
    0 < D → 0 < p₀ → 0 ≤ ρ → ρ < 1 →
    ∃ (pLow ρHigh : ℚ) (C₀ : ℝ), 0 < pLow ∧ (pLow:ℝ) ≤ p₀ ∧
    ρ ≤ (ρHigh:ℝ) ∧ ρHigh < 1 ∧ 0 < C₀ ∧ ∀ (S : Edge m n → Type)
      [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)] [∀ e, DecidableEq (S e)],
      (∀ e, Fintype.card (S e) ≤ D) →
      (∀ e, ∃ θ w, RealRedrawBounds ρ p₀ θ (w : S e → ℝ)) →
      ∀ (r : (e : Edge m n) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (T : ℕ), 0 < T →
      let q := cubicCover n T
      ∃ c : ℕ, 1 ≤ c ∧
      ∃ (fit : Data S q → (e : Edge m n) → Fit (S e) ρHigh pLow)
        (f : (ω : Data S q) → FittedSchedule
          (fittedChannels (fun e => (fit ω e).law) r hr c) (pLow:ℝ) (T:ℝ)⁻¹),
        FitsUniformRows fit ∧ (∀ ω, ImplementsGreedy (f ω).selector) ∧
        ∀ (P : Kernel S) (θ : Edge m n → ℝ) (w : (e : Edge m n) → S e → ℝ),
        (∀ e, RealRedrawBounds ρ p₀ (θ e) (w e)) →
        (∀ e i j, probability (P e i) (· = j) = entry (θ e) (w e) i j) →
        ∀ (prior : (e : Edge m n) → Law (S e))
          (v : Horizon.Optimum (CCM.horizonModel (informationModel (design prior r) P))),
        v.value T (fun _ => .unseen 0)/3 - correctedReward hmn P prior r hr T q c fit f
          ≤ C₀*correctedGrowth T

def CorrectedRedrawLearning : Prop := CorrectedRedrawStatistical ∧ CorrectedRedrawRealBounds

end
end RestlessMatchings.RedrawRegret
