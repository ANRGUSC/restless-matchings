import OAI.Optimization.LinearProgramming.RAM.Basic
import Mathlib.Tactic.Linarith

namespace RestlessMatchings.NativeSolver
open OAI.Optimization.LinearProgramming.RAM

/-- The only instruction which can install an arbitrary immediate natural in
    the address bank. Increment can grow an address by just one per step. -/
def addressLiteral : Instr → ℕ
  | .addrConst _ n => n
  | _ => 0

def programAddressBound : Program → ℕ
  | [] => 0
  | i :: rest => max (addressLiteral i) (programAddressBound rest)

private theorem literal_le {p : Program} {i : Instr} (h : i ∈ p) :
    addressLiteral i ≤ programAddressBound p := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private def indexBound (B : ℕ) (s : State ℚ) := ∀ j, s.index j ≤ B

private theorem writeIndex {s : State ℚ} {d n b : ℕ} (h : indexBound b s) (hn : n ≤ b+1) :
    indexBound (b+1) (s.putIndex d n) := by
  intro j
  by_cases hj : j=d
  · simpa [State.putIndex,hj] using hn
  · exact (show (s.putIndex d n).index j = s.index j by simp [State.putIndex,hj]) ▸
      (h j).trans (Nat.le_succ _)

private theorem execIndex {s t : State ℚ} {b : ℕ} (i : Instr)
    (h : indexBound b s) (literal : addressLiteral i ≤ b)
    (run : execInstr i s = some t) : indexBound (b+1) t := by
  have old (j) := (h j).trans (Nat.le_succ _)
  cases i <;> simp only [execInstr, Option.some.injEq] at run
  case div =>
    split at run
    · contradiction
    · injection run with eq; subst t; exact old
  all_goals subst t
  all_goals first | exact old | apply writeIndex h
  all_goals first
    | exact old _
    | exact Nat.succ_le_succ (h _)
    | exact (Nat.sub_le _ _).trans (old _)
    | exact literal.trans (Nat.le_succ _)

private theorem stepIndex {s t : State ℚ} {b : ℕ} {p : Program}
    (h : indexBound b s) (prog : programAddressBound p ≤ b) (run : step p s = some t) :
    indexBound (b+1) t := by
  cases hout : s.output with
  | some tag => simp [step,hout] at run
  | none =>
    cases hi : p[s.pc]? with
    | none => simp [step,hout,hi] at run
    | some op =>
      exact execIndex op h ((literal_le (List.mem_of_getElem? hi)).trans prog)
        (by simpa [step,hout,hi] using run)

/-- Every numeric indirect address in a solver trace has a polynomial
    bound in the dimensions and the number of executed instructions. -/
theorem addressBound {p : Program} {m d k : ℕ} {input : List ℚ}
    {t : Fin (k+1) → State ℚ} (run : Trace p (start [m,d] input) k t) :
    ∀ (i : Fin (k+1)) (j : ℕ),
      (t i).index j ≤ programAddressBound p + m + d + i.val := by
  intro i
  induction i using Fin.induction with
  | zero =>
    intro j
    rw [run.1]
    cases j with
    | zero => simp [start]; omega
    | succ j =>
      cases j with
      | zero => simp [start]
      | succ j => simp [start]
  | succ i ih =>
    have hp : programAddressBound p ≤ programAddressBound p + m + d + i.val := by omega
    exact stepIndex ih hp (run.2 i)

end RestlessMatchings.NativeSolver
