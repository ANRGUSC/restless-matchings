import SolverAudit.Statements.LearnerGuarantee
import Statements.CorrectedRedrawReal

namespace RestlessMatchings.NativeSolver

/-- One verified native optimizer drives the observed fits, rounded graph
prices, final local price rows and the schedule whose regret is bounded. -/
def NativeLearner : Prop := RedrawRegret.CorrectedRedrawLearning ∧ ∃ (g : Binary.Engine) (calls : g.Calls), NativePriorityLearner g calls

end RestlessMatchings.NativeSolver
