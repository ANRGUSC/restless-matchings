import Proofs.RedrawRuntimeAssignments
import Proofs.BPMRuntimeExtraction
import Proofs.RedrawRuntimeCounters
import Proofs.RedrawRuntimeQueue
import Statements.RedrawRuntimeEnvelope
import SolverAudit.Statements.LearnerExplore

namespace RestlessMatchings.NativeSolver
open Polynomial Planning.BPMRuntime RedrawRuntime RedrawRegret MainRegret

theorem explorationAt (m n S R T : ℕ) [NeZero n] (hmn : m ≤ n) (ρ p₀ : ℚ) :
    ExplorationAt m n S R T hmn ρ p₀ := by
  unfold ExplorationAt
  intro x w N ix
  have size : m ≤ x ∧ n ≤ x ∧ S ≤ x ∧ Nat.clog 2 (2*T) ≤ x := by dsimp only [x,learnerInputSize]; omega
  have grow : n < 2^x := (show n < 2^n from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) size.2.1)
  have room : 2*n < 2^w := by dsimp only [w]; rw [pow_add]; norm_num; omega
  have fits (i : ℕ) (hi : i ≤ n) : (Word.ofNat w i).value=i := fromNat_exact (by omega)
  obtain ⟨cycle,clearing⟩ := assignmentWordExecution m n hmn w room N ix (fits n le_rfl)
    (fun i => fits _ (i.isLt.le.trans hmn))
  let cell := 1+x^2*(4*x+2*(1+x)+9)
  have polynomial : exploreSlotPolynomial.eval x =
    2+x^2*(cell+3)+49*w+9+(1+x*(37*w+8)) := by simp [exploreSlotPolynomial,w,cell]
  constructor
  · intro block out
    have assign := cycle block (Word.ofNat w block.val) (fits _ block.isLt.le)
    refine ⟨assign.1,?_⟩
    intro s hs c hc a
    have entry (e : MainRegret.Edge m n) :
        (streamCounts s c a e).1=RedrawRuntime.Binary.countTable
          (fun i j => c e i j+if a e=some (i,j) then 1 else 0) ∧ (streamCounts s c a e).2 ≤ cell := by
      cases eqn : a e with
      | none => simp [eqn,streamCounts,cell]
      | some pair =>
        rcases pair with ⟨j,k⟩
        obtain ⟨update,time⟩ := RedrawRuntime.Binary.onlineCountUpdates.2 _ n T
          (Nat.pos_of_ne_zero (NeZero.ne n)) j k (c e) (hc e)
        refine ⟨?_,?_⟩
        · simp only [streamCounts,eqn,update,Option.some.injEq,Prod.mk.injEq]
        · simp only [streamCounts,eqn]
          apply time.trans
          dsimp only [cell]; gcongr <;> first | exact (hs e).trans size.2.2.1 | exact size.2.2.2
    refine ⟨fun e => (entry e).1,?_⟩
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => Nat.add_le_add_right (entry e).2 3)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at total
    have bound : m*n≤x^2 := by rw [pow_two]; exact Nat.mul_le_mul size.1 size.2.1
    have used := total.trans (Nat.mul_le_mul_right (cell+3) bound)
    have cost := assign.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (37*w+8) size.1) 1)
    change out.2 ≤ 1+x*(37*w+8) at cost
    rw [polynomial]; omega
  · intro e
    obtain ⟨block,assign,time⟩ := clearing e (Word.ofNat w e.2.val) (fits _ e.2.isLt.le)
    refine ⟨block,assign,time.trans ?_⟩
    rw [polynomial]; have z := Nat.mul_le_mul_right (37*w+8) size.1; omega

#print axioms explorationAt
end RestlessMatchings.NativeSolver
