import Proofs.CorrectedRedraw
import Proofs.CostedLPBridge
import Statements.RedrawRuntimeSolver

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM Estimation RedrawFit CostedLP

variable {S : Type} [Fintype S] [Nonempty S] [DecidableEq S] {data : S → S → ℚ} {ρ p₀ : ℚ}

/-- Read theta and weight coordinates from the actual optimizer. No
selection from a nonempty set of nearest fits is involved. -/
def CertifiedFitVector.fit (out : CertifiedFitVector data ρ p₀) : Fit S ρ p₀ where
  persistence := out.point theta
  weights := fun j => out.point (weight j)
  regular := (decodeOptimal data ρ p₀ _ (fitOutput data ρ p₀ out.optimal)).1

theorem CertifiedFitVector.nearest (out : CertifiedFitVector data ρ p₀) :
    ∀ t w, Regular ρ p₀ t (w : S → ℝ) →
      maxTV data (out.fit.persistence:ℝ) (fun j => (out.fit.weights j:ℝ)) ≤ maxTV data t w :=
  (decodeOptimal data ρ p₀ _ (fitOutput data ρ p₀ out.optimal)).2.2

/-- Construct the routines accepted by the uniform reward theorem from a
deterministic fitting solver and the user's price/schedule construction. -/
def routinesFromLP {m n : ℕ} (S : Edge m n → Type)
    [∀ e,Fintype (S e)] [∀ e,Nonempty (S e)] [∀ e,DecidableEq (S e)]
    (r : (e : Edge m n) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (c T : ℕ)
    (solve : (e : Edge m n) → (data : S e → S e → ℚ) → CertifiedFitVector data ρ p₀)
    (plan : (u : (e : Edge m n) → Fit (S e) ρ p₀) →
      FittedSchedule (fittedChannels (fun e => (u e).law) r hr c) (p₀:ℝ) (T:ℝ)⁻¹)
    (factor : ∀ u e, 0 < (plan u).price.w e → ∀ x, 0 < (plan u).price.factor e x 1)
    (greedy : ∀ u, ImplementsGreedy (plan u).selector) :
    LearnerRoutines S ρ p₀ r hr c T where
  fitAt e data := (solve e data).fit
  nearest e data := (solve e data).nearest
  schedule := plan
  ageOne := factor
  greedy := greedy

#print axioms CertifiedFitVector.nearest
end RestlessMatchings.RedrawRegret
