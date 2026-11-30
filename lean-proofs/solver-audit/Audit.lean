import SolverAudit.GraphWords
import SolverAudit.EngineGraphLoop
import SolverAudit.EngineExactPrices
import SolverAudit.NativeBPM
import SolverAudit.LearnerGuarantee
import SolverAudit.LearnerPhases
import SolverAudit.FitPhase
import SolverAudit.FitRegisters
import SolverAudit.SharedRedraw
import SolverAudit.RedrawCallCost
import OAI.Optimization.LinearProgramming.Optimization
import SolverAudit.MatrixTape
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

/-- A single implementation shared by the scalar queries, final local
    potentials, and redraw-model fitting. -/
noncomputable def paperEngine : Binary.Engine := Binary.fixedEngine pricingAndFittingSolver
theorem paperEngine_calls : paperEngine.Calls := Binary.fixedEngine_calls pricingAndFittingSolver

#print axioms OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
#print axioms pricingAndFittingSolver
#print axioms binaryPricingAndFittingSolver
#print axioms paperEngine_calls
#print axioms Binary.wordTicks_spec
#print axioms Binary.rawWordTicks_spec
#print axioms nativeBinaryRedraw
#print axioms Binary.nativeWordSolver
#print axioms Binary.envelopeLayout
#print axioms Binary.engineGraphLoop
#print axioms Binary.exactNativePrices
#print axioms nativeBPM
#print axioms nativePriorityLearner
#print axioms Binary.FitMachine.observedFitsForHistory
#print axioms Binary.FitMachine.readObservedFit
#print axioms policyFromFixedEngine
#print axioms fittedCallTicks
end RestlessMatchings.NativeSolver
