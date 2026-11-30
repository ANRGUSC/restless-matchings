import Statements.RedrawRuntimeAssignments
import Proofs.BPMRuntimePolicy

namespace RestlessMatchings.RedrawRuntime
open Planning.BPMRuntime RedrawRegret MainRegret

private theorem plus_exact {w} (a b : Word w) (h : a.value+b.value < 2^w) :
    (a.plus b).1.value = a.value+b.value := by
  have eq : Nat.ModEq (2^w) (a.value+b.value) (a.plus b).1.value := by
    apply Nat.modEq_iff_dvd.mpr
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add] using (Word.binaryArithmetic w a b).1
  exact (eq.eq_of_lt_of_lt h (word_bound _)).symm

private theorem minus_exact {w} (a b : Word w) (h : b.value ≤ a.value) :
    (a.minus b).1.value = a.value-b.value := by
  have eq : Nat.ModEq (2^w) (a.value-b.value) (a.minus b).1.value := by
    apply Nat.modEq_iff_dvd.mpr
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub h] using (Word.binaryArithmetic w a b).2.1
  exact (eq.eq_of_lt_of_lt ((Nat.sub_le _ _).trans_lt (word_bound a)) (word_bound _)).symm

private theorem cyclic_spec {w} (a b N : Word w) (n : ℕ) (nval : N.value=n)
    (bound : a.value+b.value < 2*n) (room : 2*n < 2^w) :
    (cyclicWord a b N).1.value = (a.value+b.value)%n ∧ (cyclicWord a b N).2 ≤ 36*w+6 := by
  have sum := plus_exact a b (bound.trans room)
  obtain ⟨cmp,cost⟩ := word_compare (a.plus b).1 N
  have addCost := (Word.binaryArithmetic w a b).2.2.2.1
  have subCost := (Word.binaryArithmetic w (a.plus b).1 N).2.2.2.2.1
  by_cases big : n ≤ a.value+b.value
  · have can : N.value ≤ (a.plus b).1.value := by simpa [sum,nval] using big
    simp only [cyclicWord,cmp,decide_eq_true can,ite_true]
    rw [minus_exact _ _ can,sum,nval,Nat.mod_eq_sub_mod big,Nat.mod_eq_of_lt (by omega)]
    exact ⟨by trivial,by omega⟩
  · have short : ¬ N.value ≤ (a.plus b).1.value := by simpa [sum,nval] using big
    have hcmp : ((a.plus b).1.atLeast N).1 = false := cmp.trans (decide_eq_false short)
    simp only [cyclicWord,hcmp,Bool.false_eq_true,ite_false]
    exact ⟨sum.trans (Nat.mod_eq_of_lt (Nat.lt_of_not_ge big)).symm,by omega⟩

theorem assignmentWordExecution : AssignmentWordExecution := by
  intro m n _ hmn w room N ix nval indices
  have assignments (block : Fin n) (b : Word w) (bv : b.value=block.val) (is : List (Fin m)) :
      (assignmentWords N b (is.map ix)).1.map Word.value = is.map (fun i => (Regret.channel hmn i block).val) ∧
      (assignmentWords N b (is.map ix)).2 ≤ 1+is.length*(37*w+8) := by
    induction is with
    | nil => simp [assignmentWords]
    | cons i is ih =>
      have bound : (ix i).value+b.value < 2*n := by rw [indices,bv]; have := i.isLt; have := block.isLt; omega
      obtain ⟨out,cost⟩ := cyclic_spec (ix i) b N n nval bound room
      have ch : (Regret.channel hmn i block).val = (i.val+block.val)%n := rfl
      simp only [List.map_cons,assignmentWords,List.length_cons,Nat.add_mul is.length 1 _,Nat.one_mul,ih.1,out,indices,bv,ch]
      exact ⟨by trivial,by omega⟩
  refine ⟨fun c b bv => by simpa using assignments c b bv (List.finRange m),?_⟩
  intro e j jv
  have ixv := indices e.1
  have eu := e.1.isLt
  have ev := e.2.isLt
  have below : (ix e.1).value ≤ N.value := by omega
  have gap := minus_exact N (ix e.1) below
  have bound : (N.minus (ix e.1)).1.value+j.value < 2*n := by rw [gap,nval,ixv,jv]; omega
  have ⟨block,cost⟩ := cyclic_spec (N.minus (ix e.1)).1 j N n nval bound room
  have cv : (clearingBlock N (ix e.1) j).1.value = (coverIndex hmn e).val := by
    change (cyclicWord (N.minus (ix e.1)).1 j N).1.value = _
    rw [block,gap,nval,ixv,jv]
    rfl
  have rest := assignments (coverIndex hmn e) (clearingBlock N (ix e.1) j).1 cv (List.finRange m)
  have subCost := (Word.binaryArithmetic w N (ix e.1)).2.2.2.2.1
  simp only [List.length_finRange] at rest
  have blockCost : (clearingBlock N (ix e.1) j).2 ≤ 49*w+9 := by dsimp only [clearingBlock]; omega
  exact ⟨cv,rest.1,Nat.add_le_add blockCost rest.2⟩

#print axioms assignmentWordExecution
end RestlessMatchings.RedrawRuntime
