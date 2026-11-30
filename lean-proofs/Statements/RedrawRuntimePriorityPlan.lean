import Statements.RedrawRuntimePadding
import Statements.RedrawRuntimePricing
import Statements.RedrawRuntimeExecution

namespace RestlessMatchings.RedrawRuntime
open MainRegret RedrawFit RedrawRegret Prediction Estimation Planning BPM CorrectedPricing

def learnerOrder (m n : ℕ) : List (Edge m n) :=
  (List.finRange (m*n)).map (edgeNumber m n).symm

structure PriorityPlan {m n : ℕ} (s : Edge m n → ℕ) {ρ p₀ : ℚ}
    (fit : (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀)
    (r : (e : Edge m n) → Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ))) (D T : ℕ)
    (solve : (e : Edge m n) → (z : ℚ) → 0 ≤ z → EdgeOptimum (fittedPriceInput (fit e) (r e) D) z) where
  prices : Vector ℚ (m+n)
  iteration : priceRun (graphIncidence m n) (fittedEdgeOracle solve) n T = some prices
  out : FinalPriceOutputs s fit r D (T:ℝ)⁻¹
  left : ∀ i, out.left i = prices[vertexNumber m n (.inl i)]
  right : ∀ j, out.right j = prices[vertexNumber m n (.inr j)]
  reads : ∀ e, out.primal e = (solve e (out.left e.1+out.right e.2)
    (add_nonneg (out.left_nonneg _) (out.right_nonneg _))).point
  policy : FittedSchedule (fittedChannels (fun e => (fit e).law) (fun e i => (r e i:ℝ)) hr D) (p₀:ℝ) (T:ℝ)⁻¹
  weights : ∀ e, policy.price.w e = (out.primal e none:ℝ)
  threshold : ∀ e i, policy.price.threshold e i = out.threshold e i
  drift : ∀ e i, policy.price.drift e i = (BPMRuntime.edgeDrift (fittedPriceInput (fit e) (r e) D)
    (BPMRuntime.normalizedPotential (fun j => out.primal e (some j))) i:ℝ)
  positive : ∀ e, 0 < policy.price.w e → ∀ i, 0 < policy.price.factor e i 1
  priority : PriorityGreedy (learnerOrder m n) policy.selector

end RestlessMatchings.RedrawRuntime
