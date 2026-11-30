import SolverAudit.LearnerStart
import SolverAudit.LearnerSizing
import SolverAudit.Statements.LearnerWidths

namespace RestlessMatchings.NativeSolver
open OAI.ExactQuantumFactoring.BitStackProgram Polynomial RedrawRuntime

theorem widthsWritten (g : Binary.Engine) (m n S R T : ℕ) (ρ p₀ : ℚ)
    (ht : 0<T) (h0 : 0≤ρ) (h1 : ρ<1) :
    let x := learnerInputSize m n S R T ρ p₀
    WidthsWritten g m n S R T ρ p₀ ∧ widthCost g m n S R T ρ p₀≤(widthPolynomial g).eval x := by
  intro x
  obtain ⟨word,size,_⟩ := Binary.LearnerSizing.sourceClock m n S R T ρ p₀ ht h0 h1
  let machine := Binary.LearnerSizing.evaluateList (sourceWidths g)
  obtain ⟨bound,trace⟩ := (machine.runs x).choose_spec
  refine ⟨⟨word,?_⟩,?_⟩
  · rw [word]; exact trace
  · simpa only [widthCost,widthPolynomial,Binary.LearnerSizing.sizeListCost,Polynomial.eval_add,unaryCode,
      List.length_replicate] using Nat.add_le_add size bound

#print axioms widthsWritten
end RestlessMatchings.NativeSolver
