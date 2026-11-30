import Statements.BPMRuntimeOutput
import Proofs.CostedLPBridge
import Proofs.BPMRuntimeReward
import Statements.Implementation.BPMRuntimeOutput

namespace RestlessMatchings.Planning.BPMRuntime
open scoped BigOperators

theorem solverCreatesEdge : SolverCreatesEdge := by
  intro s d K m c x y age rewards factors weights out
  exact ⟨solvedEdgeOfOutput K m c x y age rewards factors weights out,rfl,rfl,rfl,rfl,rfl⟩

#print axioms solverCreatesEdge

end RestlessMatchings.Planning.BPMRuntime
