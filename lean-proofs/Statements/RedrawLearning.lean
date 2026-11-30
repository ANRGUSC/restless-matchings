import Statements.RedrawInitialization
import Statements.RedrawFit

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM Estimation RedrawFit
noncomputable section

/-- Statistical conclusion of the persistent-redraw theorem for rational
regularity bounds and a real-valued underlying transition law. -/
def StatisticalRedrawRegret : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Edge m n → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] (D T : ℕ), (∀ e, Fintype.card (S e) ≤ D) → 1 < T →
    ∀ (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
      (p₀ ρ : ℚ), 0 < p₀ → 0 ≤ ρ → ρ < 1 → ∀ (θ : Edge m n → ℝ) (w : (e : Edge m n) → S e → ℝ),
      (∀ e, Regular ρ p₀ (θ e) (w e)) →
      (∀ e i j, probability (P e i) (· = j) = entry (θ e) (w e) i j) →
      ∀ (hr : ∀ e, UnitTest (r e)),
      let E := (Fintype.card (Edge m n) : ℝ)
      let δ := (T:ℝ)⁻¹
      let X := Real.log (4*E*D/δ)
      let Λ := (1-(ρ:ℝ))⁻¹
      let C := (1+Λ)/3+1/(p₀:ℝ)
      let a := (m:ℝ)*n/3
      let b := 12*m*C*Λ*Real.sqrt ((D+X)/(p₀:ℝ))
      let qmin := ⌈32*(p₀:ℝ)⁻¹*X⌉₊
      let q := explorationChoice a b T qmin
      ∃ c : ℕ, 1 ≤ c ∧ (c:ℝ) ≤ 1+Λ*Real.log T ∧
      (∀ d : ℕ, 1 ≤ d → (ρ:ℝ)^d ≤ δ → c ≤ d) ∧ (ρ:ℝ)^c ≤ δ ∧
      ∃ (fit : Data S q → (e : Edge m n) → Fit (S e) ρ p₀)
        (f : (ω : Data S q) → FittedSchedule
          (fittedChannels (fun e => (fit ω e).law) r hr c) (p₀:ℝ) δ),
        (∀ ω b, RowsWithin (rawRows q ω) (rowProb P) b →
          RowsWithin (rawRows q ω) (rowProb (fun e => (fit ω e).law)) b) ∧
        (∀ ω e, 0 < (f ω).price.w e → ∀ x, 0 < (f ω).price.factor e x 1) ∧
        (n*(q+1) ≤ T →
        ∀ v : Horizon.Optimum (CCM.horizonModel (informationModel (design prior r) P)),
          v.value T (fun _ => .unseen 0)/3 -
            (explorationLaw hmn q P prior).mean (fun ω => explorationReward r q ω +
              totalEarned (queueClearing hmn P r hr (f ω)) ((f ω).selector.model (trueChannels P r hr))
                (T-n*(q+1)) (initState hmn (f ω).price q ω)) ≤
          2*(a*b^2)^(1/3 : ℝ)*(T:ℝ)^(2/3 : ℝ)+a*(qmin+2)+m*C+4/3+
          (E*Λ+m*E/(p₀:ℝ))/3+E*(2+2/(p₀:ℝ))+m)

/-- The same conclusion exposed as a reduction to finite rational LP
attainment. The separate elimination module proves this prerequisite. -/
def PersistentRedrawLearning : Prop := RationalLPOptima → StatisticalRedrawRegret

end
end RestlessMatchings.RedrawRegret
