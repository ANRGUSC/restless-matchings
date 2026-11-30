import OAI.Computability.QuantumFactoring.BitStackRationalDivision
import OAI.Optimization.LinearProgramming.RAM.Basic

namespace RestlessMatchings.NativeSolver
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.RAM
open scoped BigOperators

/-- Each arithmetic instruction is executed by a concrete program over
    finite stacks of Boolean symbols, including normalization of rationals. -/
inductive ScalarOperation
  | add | sub | mul | div | lt

namespace ScalarOperation

def Result : ScalarOperation → Type
  | .lt => Bool
  | _ => ℚ

def encode : (o : ScalarOperation) → o.Result → List Bool
  | .add | .sub | .mul | .div => ratCode
  | .lt => Procedure.boolCode

def eval : (o : ScalarOperation) → ℚ × ℚ → o.Result
  | .add, (a,b) => a+b
  | .sub, (a,b) => a-b
  | .mul, (a,b) => a*b
  | .div, (a,b) => a/b
  | .lt, (a,b) => decide (a<b)

noncomputable def procedure : (o : ScalarOperation) →
    Procedure (prodCode ratCode ratCode) o.encode o.eval
  | .add => Procedure.ratAdd
  | .sub => Procedure.ratSub
  | .mul => Procedure.ratMul
  | .div => Procedure.ratDiv
  | .lt => ((Procedure.intSign.comp Procedure.ratNum).comp Procedure.ratSub).congrFun (by
      rintro ⟨a,b⟩
      apply Bool.eq_iff_iff.mpr
      change (decide ((a-b).num < 0) = true) ↔ (decide (a<b) = true)
      simp only [decide_eq_true_eq, lt_iff_not_ge, Rat.num_nonneg]
      exact not_congr sub_nonneg)

end ScalarOperation

end RestlessMatchings.NativeSolver
