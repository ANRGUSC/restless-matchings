import SolverAudit.BinaryRegisters
import SolverAudit.RedrawPolicy

namespace RestlessMatchings.NativeSolver
open OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.RAM
open OAI.ExactQuantumFactoring.BitStackProgram
open Binary RedrawRegret RedrawFit RedrawRuntime

/-- Charge an actual post-exploration fitting call, from its serialized
native input to its serialized, optimal primal and dual. The bound
depends on observed sample counts only through the horizon logarithm. -/
theorem fittedCallTicks {p : Program} {C k B E : ℕ} (calls : LearnerCalls p C k B E)
    (s n T : ℕ) [NeZero s] (x : Fin s) (ys : Estimation.Steps (Fin s) (executableCover n T).1)
    (ρ p₀ : ℚ) (hn : 0 < n) (valid : ∃ t w, Regular ρ p₀ t (w : Fin s → ℝ)) :
    let a := uniformEmpirical x _ ys
    let tape := fitTape ρ p₀ a (fitRows s) (fitCols s)
    let R := Fintype.card (Row (Fin s))
    let V := Fintype.card (Var (Fin s))
    let machine := solverProgram p C k B E
    let input : Input := (R,V,tape)
    let result := solve p C k B E input
    ∃ ticks, ticks ≤ (bitBound machine).eval (R+V+fittingTapeBudget s T ρ p₀) ∧
      Runs machine.program (singletonStore machine.input (inputCode input))
        (singletonStore machine.output (solutionCode result)) ticks ∧
      result = (readVectorList (fitFrame p C k ρ p₀ a) 0 V,readVectorList (fitFrame p C k ρ p₀ a) V R) ∧
      CostedLP.OptimalOutput (CostedLP.fitMatrix a ρ p₀) (CostedLP.fitRhs a ρ p₀)
        (CostedLP.minimize radius) (fun j => readTable 0 result.1 ((fitCols s) j))
        (fun i => readTable 0 result.2 ((fitRows s) i)) := by
  let a := uniformEmpirical x (executableCover n T).1 ys
  have h := calls.1 s a ρ p₀ valid
  obtain ⟨ticks,clock,run,_,_,optimal,_⟩ := binaryRun _ _ _ _ _ _ h
  have tapeSize := nativeFittingSizeAny s n T ρ p₀ hn x ys (fitRows s) (fitCols s)
  refine ⟨ticks,clock.trans (Procedure.eval_nat_mono (p:=bitBound (solverProgram p C k B E))
    (Nat.add_le_add_left tapeSize _)),run,?_,optimal⟩
  obtain ⟨_,_,trace,time,width,_,tag,_⟩ := h
  exact readSameRegisters trace time width tag

#print axioms fittedCallTicks
end RestlessMatchings.NativeSolver
