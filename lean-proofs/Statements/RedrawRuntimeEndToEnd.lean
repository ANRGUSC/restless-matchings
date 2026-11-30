import Statements.RedrawRuntimePricing
import Statements.RedrawRuntimeExecution
import Statements.RedrawRuntimeSolver

namespace RestlessMatchings.RedrawRuntime
open MainRegret Prediction Planning BPM Estimation RedrawFit RedrawRegret Binary CorrectedPricing

/-- From the two LP subroutines to the deployed learner. The theorem
supplies the prices, proves their residual, constructs the thresholds and
completed schedule, and evaluates that same policy in the regret bound.
The unconditional bit-cost conclusion covers count/transition tables. -/
def RedrawWithExactLP : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n) (S : ℕ) (p₀ ρ : ℚ),
    0 < S → 0 < p₀ → 0 ≤ ρ → ρ < 1 →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (s : Edge m n → ℕ), (∀ e, s e+1 ≤ S) →
    ∀ feasible : ∀ e, ∃ t w, Regular ρ p₀ t (w : Fin (s e+1) → ℝ),
    ∀ (r : (e : Edge m n) → Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ)))
      (T : ℕ), 0 < T →
    let q := (executableCover n T).1
    let c := (executableCutoff ρ.num.natAbs ρ.den T).1
    ∀ (solveFit : (e : Edge m n) → (a : Fin (s e+1) → Fin (s e+1) → ℚ) →
        (∃ t w, Regular ρ p₀ t (w : Fin (s e+1) → ℝ)) → CertifiedFitVector a ρ p₀)
      (solvePrice : (u : (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀) → (e : Edge m n) →
        (z : ℚ) → 0 ≤ z → EdgeOptimum (fittedPriceInput (u e) (r e) c) z),
    ∃ (fit : Data (fun e => Fin (s e+1)) q → (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀)
      (policy : (h : Data (fun e => Fin (s e+1)) q) → FittedSchedule
        (fittedChannels (fun e => (fit h e).law) (fun e i => (r e i:ℝ)) hr c) (p₀:ℝ) (T:ℝ)⁻¹),
    (∀ h e, let data := preparedMatrix (s e+1).bits (observedCounts h e)
      (fit h e).persistence = (solveFit e data (feasible e)).point theta ∧
      ∀ j, (fit h e).weights j = (solveFit e data (feasible e)).point (weight j)) ∧
    (∀ h, ∃ p : Vector ℚ (m+n), priceRun (graphIncidence m n) (fittedEdgeOracle (solvePrice (fit h))) n T = some p ∧
      ∃ out : FinalPriceOutputs s (fit h) r c (T:ℝ)⁻¹,
      (∀ i, out.left i = p[vertexNumber m n (.inl i)]) ∧ (∀ j, out.right j = p[vertexNumber m n (.inr j)]) ∧
      (∀ e, out.primal e = (solvePrice (fit h) e (out.left e.1+out.right e.2)
        (add_nonneg (out.left_nonneg _) (out.right_nonneg _))).point) ∧
      (∀ e, (policy h).price.w e = (out.primal e none:ℝ)) ∧
      (∀ e i, (policy h).price.threshold e i = out.threshold e i) ∧
      (∀ e i, (policy h).price.drift e i = (BPMRuntime.edgeDrift (fittedPriceInput (fit h e) (r e) c)
        (BPMRuntime.normalizedPotential (fun j => out.primal e (some j))) i:ℝ)) ∧
      ImplementsGreedy (policy h).selector) ∧
    (∀ (P : Kernel (fun e => Fin (s e+1))) (θ : Edge m n → ℝ) (w : (e : Edge m n) → Fin (s e+1) → ℝ),
      (∀ e, Regular ρ p₀ (θ e) (w e)) →
      (∀ e i j, probability (P e i) (· = j) = entry (θ e) (w e) i j) →
      ∀ (prior : (e : Edge m n) → Law (Fin (s e+1)))
        (v : Horizon.Optimum (CCM.horizonModel (informationModel (design prior (fun e i => (r e i:ℝ))) P))),
      v.value T (fun _ => .unseen 0)/3 - correctedReward hmn P prior (fun e i => (r e i:ℝ)) hr T q c fit policy
        ≤ C₀*correctedGrowth T) ∧
    ∀ h, constructionCost (observedCounts h) (fit h) c ≤
      Fintype.card (Edge m n)*S*(rowBudget S (1+Nat.clog 2 (2*T)) + S*tableBudget (outputWidth (fit h)) c)

end RestlessMatchings.RedrawRuntime
