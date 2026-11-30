import SolverAudit.BPMComplete
import OAI.Optimization.LinearProgramming.Optimization

namespace RestlessMatchings.NativeSolver

theorem nativeBPM : Binary.NativeBPMStatement :=
  Binary.bpmFromOptimizer OAI.Optimization.LinearProgramming.strongly_polynomial_optimization

#print axioms nativeBPM
end RestlessMatchings.NativeSolver
