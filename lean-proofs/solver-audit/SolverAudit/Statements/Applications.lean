import SolverAudit.Statements.Addresses
import OAI.Optimization.LinearProgramming.Specification
import Statements.Implementation.CostedLPBridge
import Statements.Implementation.RedrawLP

namespace RestlessMatchings.NativeSolver
open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM
open RestlessMatchings.CostedLP
open scoped BigOperators

variable {I V : Type} [Fintype I] [Fintype V]

/-- Exact input tape, run, complexity bounds and decoded registers for one
    call. The conversion from instruction counts to binary running time is
    a separate obligation. -/
def returns {m d : ℕ} (p : Program) (C e B E : ℕ) (rows : I ≃ Fin m) (cols : V ≃ Fin d)
    (A : Matrix I V ℚ) (b : I → ℚ) (c : V → ℚ) (good : (V → ℚ) → Prop) : Prop :=
  let input := lpInput (A.submatrix rows.symm cols.symm) (b ∘ rows.symm) ++ List.ofFn (c ∘ cols.symm)
  ∃ (k : ℕ) (t : Fin (k+1) → State ℚ),
    Trace p (start [m,d] input) k t ∧ k ≤ polyBound C e (m+d) ∧
    (∀ i, scalarBound (polyBound B E (totalBits input)) (t i)) ∧
    (∀ i j, (t i).index j ≤ programAddressBound p + m + d + i.val) ∧
    (t (Fin.last k)).output = some 1 ∧
    OptimalOutput A b c (readVector (t (Fin.last k)) 0 d ∘ cols)
      (readVector (t (Fin.last k)) d m ∘ rows) ∧
    good (readVector (t (Fin.last k)) 0 d ∘ cols)

end RestlessMatchings.NativeSolver
