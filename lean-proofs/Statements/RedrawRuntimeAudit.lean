import Statements.RedrawRuntimeKernel
import Statements.RedrawRuntimeRows
import Statements.RedrawRuntimePolicy
import Statements.CostedLPBridge

namespace RestlessMatchings.RedrawRuntime
open RedrawFit CostedLP

/-- Read a certified optimizing vector's actual persistence and redraw
weights. These supplied coordinates minimize fitting loss against every
real feasible model, including irrational true models. -/
def CertifiedFitCoordinates : Prop :=
  ∀ (S : Type) [Fintype S] [Nonempty S] [DecidableEq S] (data : S → S → ℚ)
    (ρ p₀ : ℚ) (x : Var S → ℚ) (dual : Row S → ℚ),
    OptimalOutput (fitMatrix data ρ p₀) (fitRhs data ρ p₀) (minimize radius) x dual →
    Regular ρ p₀ (x theta : ℝ) (fun j => (x (weight j) : ℝ)) ∧
    ∀ t w, Regular ρ p₀ t (w : S → ℝ) →
      maxTV data (x theta : ℝ) (fun j => (x (weight j):ℝ)) ≤ maxTV data t w

/-- Verified stages in the efficient learner. The uniform statistical
conclusion names the supplied fitter and scheduler used in its reward. -/
def LearnerRuntimeComponents : Prop :=
  CutoffAndEmpiricalEncoding ∧
  (∃ run : Binary.CutoffProgram, Binary.LearnerCutoffRuntime run) ∧
  Binary.EmpiricalRowRuntime ∧ Binary.FittedKernelRuntime ∧
  CertifiedFitCoordinates ∧ RedrawRegret.CorrectedImplementedReward

end RestlessMatchings.RedrawRuntime
