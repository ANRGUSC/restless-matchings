import SolverAudit.Statements.Applications
import SolverAudit.Statements.BinaryOutput

namespace RestlessMatchings.NativeSolver.Binary
open Matrix Polynomial OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming (lpInput readVector)
open OAI.Optimization.LinearProgramming.RAM (totalBits)
open RestlessMatchings.CostedLP

variable {I V : Type} [Fintype I] [Fintype V]

/-- On the actual row-major matrix, right-hand side and objective, the
    bit program halts with two serialized rational vectors. Its step
    count is bounded in terms of dimensions and rational input bits. -/
def bitReturns {f : Input → Solution} (machine : P inputCode solutionCode f) (bound : Polynomial ℕ)
    {m d : ℕ} (rows : I ≃ Fin m) (cols : V ≃ Fin d) (A : Matrix I V ℚ) (b : I → ℚ)
    (c : V → ℚ) (good : (V → ℚ) → Prop) : Prop :=
  let tape := lpInput (A.submatrix rows.symm cols.symm) (b ∘ rows.symm) ++ List.ofFn (c ∘ cols.symm)
  let result := f (m,d,tape)
  let x := fun j => readTable 0 result.1 (cols j)
  let y := fun i => readTable 0 result.2 (rows i)
  ∃ ticks, ticks ≤ bound.eval (m+d+totalBits tape) ∧
    Runs machine.program (singletonStore machine.input (inputCode (m,d,tape)))
      (singletonStore machine.output (solutionCode result)) ticks ∧
    result.1.length=d ∧ result.2.length=m ∧ OptimalOutput A b c x y ∧ good x

noncomputable def bitBound {f : Input → Solution} (mach : P inputCode solutionCode f) :
    Polynomial ℕ := mach.bound.comp (C 12*(X+1))

end RestlessMatchings.NativeSolver.Binary
