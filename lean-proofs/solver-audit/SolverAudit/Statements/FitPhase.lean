import SolverAudit.Statements.FitObserved
import Statements.Implementation.RedrawRuntimePolicy
import Statements.RedrawRuntimeEnvelope

namespace RestlessMatchings.NativeSolver.Binary.FitMachine
open OAI.ExactQuantumFactoring.BitStackProgram
open RedrawRuntime RedrawFit RedrawRegret MainRegret Polynomial

def historyInput {m n q : ℕ} {s : Edge m n → ℕ} (ρ p₀ : ℚ)
    (hist : Data (fun e => Fin (s e+1)) q) (e : Edge m n) : Source :=
  (s e+1,ratWords ρ,ratWords p₀,(observedWords (hist e).1 (hist e).2).1)

noncomputable def fitPhasePolynomial (g : Engine) : Polynomial ℕ := X*X*fitWork g

noncomputable def historyOutput (g : Engine) {m n q : ℕ} {s : Edge m n → ℕ} (ρ p₀ : ℚ)
    (hist : Data (fun e => Fin (s e+1)) q) (e : Edge m n) :=
  let a := RedrawRuntime.Binary.preparedMatrix (s e+1).bits (observedCounts hist e)
  g.result (Fintype.card (Row (Fin (s e+1))),Fintype.card (Var (Fin (s e+1))),
    fitTape ρ p₀ a (fitRows _) (fitCols _))

end RestlessMatchings.NativeSolver.Binary.FitMachine
