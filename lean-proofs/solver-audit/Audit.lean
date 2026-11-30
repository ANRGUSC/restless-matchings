import OAI.Optimization.LinearProgramming.Optimization
import SolverAudit.Applications

namespace RestlessMatchings.NativeSolver

/-- The upstream optimizer supplies actual bounded RAM traces for the
    numbered input matrices. Its decoded outputs satisfy the exact pair
    of paper LP contracts checked on Lean 4.27 and 4.34. -/
theorem pricingAndFittingSolver : PricingAndFittingRuns :=
  applications OAI.Optimization.LinearProgramming.strongly_polynomial_optimization

#print axioms OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
#print axioms pricingAndFittingSolver
end RestlessMatchings.NativeSolver
