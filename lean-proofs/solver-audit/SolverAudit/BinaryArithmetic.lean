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

noncomputable def polynomial : Polynomial ℕ :=
  add.procedure.bound + sub.procedure.bound + mul.procedure.bound +
    div.procedure.bound + lt.procedure.bound

private theorem bound_le (op : ScalarOperation) (n : ℕ) :
    op.procedure.bound.eval n ≤ polynomial.eval n := by
  cases op <;> simp only [polynomial, Polynomial.eval_add] <;> omega

end ScalarOperation

private theorem bits_length (n : ℕ) : n.bits.length ≤ n.log2+1 := by
  rw [Nat.size_eq_bits_len, Nat.size_le, Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) n

theorem rationalCode_length (x : ℚ) : (ratCode x).length ≤ 4*ratBits x := by
  simp only [ratCode, prodCode, pairBits_length, intCode, intData, Procedure.boolCode,
    List.length_cons, List.length_nil, ratBits]
  have := bits_length x.num.natAbs
  have := bits_length x.den
  omega

/-- The two input register numbers are read from the actual instruction.
    An indirect transfer has no rational arithmetic call. -/
def instructionArithmetic : Instr → Option (ScalarOperation × ℕ × ℕ)
  | .add _ a b => some (.add,a,b)
  | .sub _ a b => some (.sub,a,b)
  | .mul _ a b => some (.mul,a,b)
  | .div _ a b => some (.div,a,b)
  | .branchLT a b _ _ => some (.lt,a,b)
  | _ => none

noncomputable def operationTicks (op : ScalarOperation) (x : ℚ × ℚ) : ℕ :=
  Classical.choose (op.procedure.runs x)

theorem operationTicks_exec (op : ScalarOperation) (x : ℚ × ℚ) :
    Runs op.procedure.program
      (singletonStore op.procedure.input (prodCode ratCode ratCode x))
      (singletonStore op.procedure.output (op.encode (op.eval x))) (operationTicks op x) :=
  (Classical.choose_spec (op.procedure.runs x)).2

private theorem operationTicks_le (op : ScalarOperation) (a b : ℚ) {B : ℕ}
    (ha : ratBits a ≤ B) (hb : ratBits b ≤ B) :
    operationTicks op (a,b) ≤ ScalarOperation.polynomial.eval (12*B+1) := by
  have h := (Classical.choose_spec (op.procedure.runs (a,b))).1
  apply h.trans
  apply (ScalarOperation.bound_le op _).trans
  apply Procedure.eval_nat_mono
  simp only [prodCode, pairBits_length]
  have := rationalCode_length a
  have := rationalCode_length b
  omega

noncomputable def arithmeticTicks (p : Program) (s : State ℚ) : ℕ :=
  match p[s.pc]?.bind instructionArithmetic with
  | none => 0
  | some (op,a,b) => operationTicks op (s.data a,s.data b)

/-- Total Boolean-stack work for all rational computations and comparisons
    on a particular solver execution. The counted programs consume the two
    canonical binary operands and return the exact encoded result. -/
theorem traceArithmeticTicks {p : Program} {k B : ℕ} {t : Fin (k+1) → State ℚ}
    (width : ∀ i, scalarBound B (t i)) :
    (∑ i : Fin k, arithmeticTicks p (t i.castSucc)) ≤ k * ScalarOperation.polynomial.eval (12*B+1) := by
  calc
    _ ≤ ∑ _ : Fin k, ScalarOperation.polynomial.eval (12*B+1) := by
      apply Finset.sum_le_sum
      intro i _
      unfold arithmeticTicks
      split
      · exact Nat.zero_le _
      · exact operationTicks_le _ _ _ (width _ _) (width _ _)
    _ = _ := by simp

end RestlessMatchings.NativeSolver
