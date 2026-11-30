import SolverAudit.LearnerDeploy
import SolverAudit.LearnerSlot
import Proofs.RedrawRuntimeCover
import SolverAudit.Statements.LearnerInstalled

namespace RestlessMatchings.NativeSolver
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Planning BPM BPMRuntime
open Polynomial CorrectedPricing
open OAI.Optimization.LinearProgramming.RAM

variable {m n D T : ℕ} {g : Binary.Engine} {calls : g.Calls} {s : Edge m n → ℕ} {ρ p₀ : ℚ}
  {fit : ∀ e, Fit (Fin (s e+1)) ρ p₀} {r : ∀ e, Fin (s e+1) → ℚ} {hr : ∀ e, UnitTest (fun i => (r e i:ℝ))}
  {plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e))} {b B : ℕ}

end RestlessMatchings.NativeSolver
