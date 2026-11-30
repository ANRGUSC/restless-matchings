import OAI.Optimization.LinearProgramming.Optimization
import SolverAudit.BinarySolver
import SolverAudit.NativeRedraw

namespace RestlessMatchings.NativeSolver

/-- The upstream optimizer supplies actual bounded RAM traces for the
    numbered input matrices. Its decoded outputs satisfy the exact pair
    of paper LP contracts checked on Lean 4.27 and 4.34. -/
theorem pricingAndFittingSolver : PricingAndFittingRuns :=
  applications OAI.Optimization.LinearProgramming.strongly_polynomial_optimization

/-- One binary machine solves both paper LPs and serializes the actual
    optimal primal and dual vectors within one input-bit polynomial. -/
theorem binaryPricingAndFittingSolver : Binary.BinaryPricingAndFitting :=
  Binary.binaryApplications pricingAndFittingSolver

#print axioms OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
#print axioms pricingAndFittingSolver
#print axioms binaryPricingAndFittingSolver
#print axioms nativeBinaryRedraw
end RestlessMatchings.NativeSolver
