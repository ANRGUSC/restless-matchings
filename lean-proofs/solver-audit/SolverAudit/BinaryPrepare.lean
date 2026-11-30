import SolverAudit.BinaryLoop
import SolverAudit.Statements.BinaryPrepare

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.RAM (Instr polyBound ratBits totalBits Trace scalarBound start State)
open Polynomial
noncomputable section

private theorem log2_le_bits (n : ℕ) : n.log2 ≤ n.bits.length := by
  rw [Nat.size_eq_bits_len,Nat.log2_eq_log_two]
  by_cases h : n=0
  · simp [h]
  · exact (Nat.log_lt_of_lt_pow h (Nat.lt_size_self n)).le

private theorem width_le_code (q : ℚ) : ratBits q ≤ (ratCode q).length := by
  simp only [ratCode, prodCode, pairBits_length, intCode, intData, Procedure.boolCode,
    List.length_cons, List.length_nil, ratBits]
  have := log2_le_bits q.num.natAbs
  have := log2_le_bits q.den
  omega

theorem inputWidths (m d : ℕ) (input : List ℚ) :
    m+d ≤ (inputCode (m,d,input)).length ∧ totalBits input ≤ (inputCode (m,d,input)).length ∧
    (inputCode (m,d,input)).length ≤ 12*(m+d+totalBits input+1) := by
  have table : totalBits input ≤ (listCode ratCode input).length ∧
      (listCode ratCode input).length ≤ 10*totalBits input+1 := by
    induction input with
    | nil => simp [totalBits,listCode]
    | cons a xs ih =>
      have hl := width_le_code a
      have hu := rationalCode_length a
      have h₁ : 1 ≤ ratBits a := by unfold ratBits; omega
      simp only [listCode_length_cons,totalBits,List.map_cons,List.sum_cons] at ih ⊢
      omega
  simp only [inputCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
  omega

theorem compute_correct {p : List Instr} {c e b l m d k : ℕ} {input : List ℚ}
    {t : Fin (k+1) → State ℚ} (run : Trace p (start [m,d] input) k t)
    (time : k ≤ polyBound c e (m+d))
    (width : ∀ i, scalarBound (polyBound b l (totalBits input)) (t i))
    {tag : ℕ} (halt : (t (Fin.last k)).output=some tag) :
    compute p c e b l (m,d,input) =
      snapshot ((capacityPoly p c e).eval (inputCode (m,d,input)).length) (t (Fin.last k)) := by
  let N := (inputCode (m,d,input)).length
  let T := polyBound c e N
  let n := (capacityPoly p c e).eval N
  have ⟨hdim,hbits,_⟩ := inputWidths m d input
  have mono (C E : ℕ) {i j : ℕ} (h : i≤j) : polyBound C E i ≤ polyBound C E j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)
  have hk : k≤T := time.trans (mono _ _ hdim)
  have size : n=programLiterals p+programAddressBound p+1+N+T := capacity_eval _ _ _ _
  have big (i) : scalarBound (polyBound b l N) (t i) := fun j => (width i j).trans (mono _ _ hbits)
  have htrace := guardedTrace run big (n:=n) (H:=programLiterals p+T)
    (by omega) (by dsimp [N] at *; omega) (by omega) (le_of_eq (guard_eval p c e b l N).symm)
    (Fin.last k)
  change (guardedStep p)^[k] _ = _ at htrace
  have htag : (snapshot n (t (Fin.last k))).tag ≠ 0 := by simp [snapshot,Frame.tag,halt]
  change ((guardedStep p)^[T] ((guardPoly p c e b l).eval N, _)).2 = _
  rw [show T = (T-k)+k by omega, Function.iterate_add_apply, htrace, finishEarly htag]

end
end RestlessMatchings.NativeSolver.Binary
