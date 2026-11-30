import SolverAudit.FitObserved
import Proofs.RedrawRuntimeExecution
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

/-- The learner's initialization pays every fitting call once. Each such call
    writes the unique pair of register lists decoded by the fitted policy. -/
theorem observedFitsForHistory (g : Engine) (m n S R T : ℕ) (hn : 0 < n)
    (ρ p₀ : ℚ) (s : Edge m n → ℕ) (hs : ∀ e, s e+1 ≤ S)
    (hist : Data (fun e => Fin (s e+1)) (executableCover n T).1) :
    let x := learnerInputSize m n S R T ρ p₀
    (∑ e, ticks g (historyInput ρ p₀ hist e)) ≤ (fitPhasePolynomial g).eval x ∧
    ∀ e, let src := historyInput ρ p₀ hist e
      Runs (execute g).program (singletonStore (execute g).input (srcCode src))
        (singletonStore (execute g).output (solutionCode (historyOutput g ρ p₀ hist e))) (ticks g src) := by
  intro x
  have sizes : m ≤ x ∧ n ≤ x ∧ S ≤ x ∧ scalarDigits ρ ≤ x ∧ scalarDigits p₀ ≤ x ∧ 1+Nat.clog 2 (2*T) ≤ x := by
    dsimp only [x,learnerInputSize]; omega
  obtain ⟨hm,hN,hS,hr,hp,hw⟩ := sizes
  have individual (e : Edge m n) := (observedFitRun g (s e+1) n T hn ρ p₀
    (hist e).1 (hist e).2 x ((hs e).trans hS) hw hr hp).2
  constructor
  · have sum := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => (individual e).1)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at sum
    simpa only [historyInput,fitPhasePolynomial,Polynomial.eval_mul,Polynomial.eval_X] using
      sum.trans (Nat.mul_le_mul_right ((fitWork g).eval x) (Nat.mul_le_mul hm hN))
  · intro e
    dsimp only [historyOutput]
    rw [preparedObserved hist e]
    exact (individual e).2

#print axioms observedFitsForHistory
end RestlessMatchings.NativeSolver.Binary.FitMachine
