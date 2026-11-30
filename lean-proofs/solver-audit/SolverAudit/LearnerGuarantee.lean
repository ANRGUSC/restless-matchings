import SolverAudit.LearnerPhases
import SolverAudit.LearnerExplorationControl
import SolverAudit.Statements.LearnerGuarantee

namespace RestlessMatchings.NativeSolver
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Estimation Planning BPM

theorem decisionBounds (g : Binary.Engine) : DecisionBounds g := by
  intro x cap
  simp only [cap,learnerDecisionPolynomial,Polynomial.eval_add]
  omega

theorem nativePriorityLearner (g : Binary.Engine) (calls : g.Calls) : NativePriorityLearner g calls := by
  refine ⟨decisionBounds g,?_⟩
  intro m n _ _ hmn S p₀ ρ hS hp h0 h1
  obtain ⟨C,pos,regret⟩ := priorityLearnerReward m n hmn S p₀ ρ hS hp h0 h1
  refine ⟨C,pos,?_⟩
  intro s size valid r hr T hT q D fitter fitted
  let solve := fun (u : ∀ e, Fit (Fin (s e+1)) ρ p₀) e => nativeLearnerPrice (D:=D) g calls (u e) (r e) (hr e)
  obtain ⟨make,reward⟩ := regret s size r hr T hT fitter solve
  refine ⟨make,?_,reward⟩
  intro b bits
  refine ⟨runningExploration _ _ _ _ _ hmn _ _,?_⟩
  intro hist
  apply historyExecution hmn g calls s size h0 h1 hT valid r hr hist
  exact planExecution g calls m n S b T hmn ρ p₀ hp h0 h1 hT s size r hr bits (fitted hist)
    (fitRegisterWidth g calls S T s size ρ p₀ valid hist) (make (fitted hist))

#print axioms nativePriorityLearner
end RestlessMatchings.NativeSolver
