import SolverAudit.BinaryRegisters
import SolverAudit.RedrawPolicy

namespace RestlessMatchings.NativeSolver
open OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.RAM
open CostedLP Binary

/-- The optimizer's polynomial bit-stack execution applies uniformly
on every admitted call of the very program that defines the policy. -/
def NativeBinaryRedraw : Prop :=
  ∃ (p : Program) (C k B E : ℕ),
    LearnerCalls p C k B E ∧ PolicyFromProgram p C k B E ∧
    ∀ (I V : Type) [Fintype I] [Fintype V] (m d : ℕ) (rows : I ≃ Fin m) (cols : V ≃ Fin d)
      (A : Matrix I V ℚ) (rhs : I → ℚ) (obj : V → ℚ) (good : (V → ℚ) → Prop),
      returns p C k B E rows cols A rhs obj good →
      let machine := solverProgram p C k B E
      let tape := lpInput (A.submatrix rows.symm cols.symm) (rhs ∘ rows.symm) ++ List.ofFn (obj ∘ cols.symm)
      let frame := solverFrame p C k m d tape
      bitReturns machine (bitBound machine) rows cols A rhs obj good ∧
        solve p C k B E (m,d,tape) = (readVectorList frame 0 d,readVectorList frame d m)

theorem binaryRedrawFromOptimizer (optimizer : StronglyPolynomialOptimization) : NativeBinaryRedraw := by
  obtain ⟨p,C,k,B,E,calls,policy⟩ :=
    nativeRedrawPolicy (applications optimizer)
  refine ⟨p,C,k,B,E,calls,policy,?_⟩
  intro I V _ _ m d rows cols A b c good h
  refine ⟨binaryRun rows cols A b c good h,?_⟩
  obtain ⟨ticks,t,trace,time,width,_,halt,_⟩ := h
  exact readSameRegisters trace time width halt

#print axioms binaryRedrawFromOptimizer
end RestlessMatchings.NativeSolver
