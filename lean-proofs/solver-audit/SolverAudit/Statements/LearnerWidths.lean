import SolverAudit.Statements.LearnerSizing
import SolverAudit.Statements.LearnerStart

namespace RestlessMatchings.NativeSolver
open OAI.ExactQuantumFactoring.BitStackProgram Polynomial RedrawRuntime

noncomputable def sourceWidths (g : Binary.Engine) : List (Polynomial ℕ) :=
  let E := Binary.engineEnvelope g X
  let h := learnerLayoutPolynomial g.B g.E
  let H := finalSizePolynomial g
  [X+2,h,H,E.queryWidth.comp H,E.outputWidth.comp H,slotWidthPolynomial g]

noncomputable def widthPolynomial (g : Binary.Engine) :=
  Binary.LearnerSizing.sizeListCost (sourceWidths g)

noncomputable def widthCost (g : Binary.Engine) (m n S R T : ℕ) (ρ p₀ : ℚ) :=
  let x := learnerInputSize m n S R T ρ p₀
  let source := Binary.LearnerSizing.datum m n S R T ρ p₀
  (Binary.LearnerSizing.makeUnary source).2+((Binary.LearnerSizing.evaluateList (sourceWidths g)).runs x).choose

def WidthsWritten (g : Binary.Engine) (m n S R T : ℕ) (ρ p₀ : ℚ) : Prop :=
  let x := learnerInputSize m n S R T ρ p₀
  let source := Binary.LearnerSizing.datum m n S R T ρ p₀
  let word := (Binary.LearnerSizing.makeUnary source).1
  let machine := Binary.LearnerSizing.evaluateList (sourceWidths g)
  word=unaryCode x ∧
    Runs machine.program (singletonStore machine.input word)
      (singletonStore machine.output (listCode unaryCode ((sourceWidths g).map (fun p => p.eval x)))) (machine.runs x).choose

end RestlessMatchings.NativeSolver
