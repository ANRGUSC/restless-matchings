import SolverAudit.LearnerGuarantee
import Proofs.CorrectedRedrawReal
import OAI.Optimization.LinearProgramming.Optimization
import SolverAudit.Statements.NativeLearner

namespace RestlessMatchings.NativeSolver

theorem nativeLearner : NativeLearner := by
  let h := applications OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  exact ⟨RedrawRegret.correctedRedrawLearning,Binary.fixedEngine h,Binary.fixedEngine_calls h,nativePriorityLearner _ _⟩

#print axioms nativeLearner
end RestlessMatchings.NativeSolver
