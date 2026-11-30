import SolverAudit.PolicyEngine
import SolverAudit.RedrawPolicy

namespace RestlessMatchings.NativeSolver

/-- The price planner and statistical learner may select one particular
binary optimizer, including the same tie choices on every repeated LP. -/
theorem policyFromEngine (engine : Binary.Engine) (calls : engine.Calls) :
    PolicyFromProgram engine.program engine.C engine.e engine.B engine.E := by
  apply policyFromLearnerCalls
  exact ⟨fun _ _ a ρ p₀ reg => (calls.fit _ a ρ p₀ reg _ _).1,
    fun _ _ m z age reward hz => (calls.price _ _ m z age reward hz _ _).1⟩

theorem policyFromFixedEngine (h : PricingAndFittingRuns) :
    let g := Binary.fixedEngine h
    PolicyFromProgram g.program g.C g.e g.B g.E :=
  policyFromEngine _ (Binary.fixedEngine_calls h)

#print axioms policyFromFixedEngine
end RestlessMatchings.NativeSolver
