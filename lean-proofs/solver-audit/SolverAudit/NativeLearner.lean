import SolverAudit.LearnerGuarantee
import Proofs.CorrectedRedrawReal
import OAI.Optimization.LinearProgramming.Optimization

namespace RestlessMatchings.NativeSolver

/-- One verified native optimizer drives the observed fits, rounded graph
prices, final local price rows and the schedule whose regret is bounded. -/
def NativeLearner : Prop := RedrawRegret.CorrectedRedrawLearning ∧ ∃ (g : Binary.Engine) (calls : g.Calls), NativePriorityLearner g calls

theorem nativeLearner : NativeLearner := by
  let h := applications OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  exact ⟨RedrawRegret.correctedRedrawLearning,Binary.fixedEngine h,Binary.fixedEngine_calls h,nativePriorityLearner _ _⟩

#print axioms nativeLearner
end RestlessMatchings.NativeSolver
