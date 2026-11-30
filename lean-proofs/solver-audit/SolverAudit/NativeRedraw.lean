import SolverAudit.BinaryRedrawPolicy
import OAI.Optimization.LinearProgramming.Optimization

namespace RestlessMatchings.NativeSolver

/-- The single pinned native optimizer and its compiled bit-stack simulator
generate all LP outputs used by the policy in the regret theorem. -/
theorem nativeBinaryRedraw : NativeBinaryRedraw :=
  binaryRedrawFromOptimizer OAI.Optimization.LinearProgramming.strongly_polynomial_optimization

#print axioms nativeBinaryRedraw
end RestlessMatchings.NativeSolver
