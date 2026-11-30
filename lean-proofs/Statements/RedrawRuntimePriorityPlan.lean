import Statements.RedrawRuntimePadding
import Statements.RedrawRuntimePricing
import Proofs.RedrawRuntimePolicy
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

/-- Evaluate the numbered-edge, fully padded policy on the true channel.
Fitting is performed on its observed count matrix; the final prices and
edge data for each given fitted model are exposed by the returned plan. -/
def PriorityLearnerReward : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n) (S : ℕ) (p₀ ρ : ℚ),
    0 < S → 0 < p₀ → 0 ≤ ρ → ρ < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ s : Edge m n → ℕ, (∀ e, s e+1 ≤ S) →
    ∀ (r : (e : Edge m n) → Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ))) (T : ℕ), 0 < T →
    let q := (executableCover n T).1
    let D := (executableCutoff ρ.num.natAbs ρ.den T).1
    ∀ (fitter : (e : Edge m n) → (a : Fin (s e+1) → Fin (s e+1) → ℚ) → CertifiedFitVector a ρ p₀)
      (solver : (u : (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀) → (e : Edge m n) → (z : ℚ) →
        0 ≤ z → EdgeOptimum (fittedPriceInput (u e) (r e) D) z),
    let fitted := fun (hist : Data (fun e => Fin (s e+1)) q) e =>
      (fitter e (Binary.preparedMatrix (s e+1).bits (observedCounts hist e))).fit
    ∃ make : ∀ u, PriorityPlan s u r hr D T (solver u),
    ∀ (P : Kernel (fun e => Fin (s e+1))) (θ : Edge m n → ℝ) (w : (e : Edge m n) → Fin (s e+1) → ℝ),
      (∀ e, Regular ρ p₀ (θ e) (w e)) → (∀ e i j, probability (P e i) (· = j) = entry (θ e) (w e) i j) →
      ∀ (prior : (e : Edge m n) → Law (Fin (s e+1)))
        (v : Horizon.Optimum (CCM.horizonModel (informationModel (design prior (fun e i => (r e i:ℝ))) P))),
      v.value T (fun _ => .unseen 0)/3 - correctedReward hmn P prior (fun e i => (r e i:ℝ)) hr
        T q D fitted (fun hist => (make (fitted hist)).policy) ≤ C*correctedGrowth T

end RestlessMatchings.RedrawRuntime
