import SolverAudit.Statements.LearnerGraph
import SolverAudit.Statements.LearnerModelWords

namespace RestlessMatchings.NativeSolver
open Polynomial OAI.Optimization.LinearProgramming.RAM
open MainRegret RedrawFit RedrawRuntime

noncomputable def fittedFieldsWork {m n : ℕ} (s : Edge m n → ℕ) {ρ p₀ : ℚ}
    (fit : ∀ e, Fit (Fin (s e+1)) ρ p₀) (D h : ℕ) :=
  ∑ e : Edge m n, ∑ j : Fin (s e+1), ∑ d : Fin D, ((Binary.modelEntry (fit e) j D h (d.val+1)).2.2+32*(h+1))

noncomputable def fieldsPolynomial (g : Binary.Engine) : Polynomial ℕ :=
  (X^3*(Binary.modelEntryPolynomial+32*(X+1))).comp (learnerLayoutPolynomial g.B g.E)

end RestlessMatchings.NativeSolver
