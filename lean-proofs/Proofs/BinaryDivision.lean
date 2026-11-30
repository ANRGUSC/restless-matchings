import Statements.BinaryDivision
import Proofs.BPMRuntimeSlack

namespace RestlessMatchings.Planning.BPMRuntime.Word

private theorem zeroValue (w : ℕ) : (zero w).value = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [zero,value,ih]

theorem binaryDivision : BinaryDivision := by
  intro n w x d hd lane
  induction x with
  | nil => simp [divModWord,value,zeroValue]
  | @cons n bit xs ih =>
    obtain ⟨q,r,cost,hrec⟩ : ∃ q r c, divModWord d xs = (q,r,c) := ⟨_,_,_,rfl⟩
    rw [hrec] at ih
    obtain ⟨hq,hr,hcost⟩ := ih
    have remLt : r.value < d.value := hr ▸ Nat.mod_lt _ hd
    have decomp : r.value + d.value*q.value = xs.value := by rw [hq,hr,Nat.mod_add_div]
    obtain ⟨shift,c₁,k₁,hshift⟩ : ∃ s c k, ripple r r bit = (s,c,k) := ⟨_,_,_,rfl⟩
    obtain ⟨diff,take,k₂,htrial⟩ : ∃ s c k, ripple shift d.invert true = (s,c,k) := ⟨_,_,_,rfl⟩
    have s₁ := ripple_spec r r bit
    have s₂ := ripple_spec shift d.invert true
    rw [hshift] at s₁
    rw [htrial] at s₂
    dsimp only at s₁ s₂
    have inv := invert_spec d
    have diffLt := word_bound diff
    have bitBound : bit.toNat ≤ 1 := by cases bit <;> decide
    have shifted : shift.value = r.value*2 + bit.toNat := by
      cases c₁ <;> simp_all only [Bool.toNat_true,Bool.toNat_false,Nat.mul_zero,Nat.mul_one] <;> omega
    have step (result : Word w) (rBound : result.value < d.value)
        (eq : result.value + d.value*take.toNat = shift.value) :
        (cons take q).value = (cons bit xs).value / d.value ∧
        result.value = (cons bit xs).value % d.value := by
      have spec : (cons bit xs).value = result.value+d.value*(cons take q).value := by
        simp only [value,Nat.mul_add]
        nlinarith [decomp,eq,shifted]
      rw [spec,Nat.add_mul_div_left _ _ hd,Nat.add_mul_mod_self_left,Nat.div_eq_of_lt rBound,
        Nat.mod_eq_of_lt rBound,zero_add]
      exact ⟨rfl,rfl⟩
    simp only [divModWord,hrec,hshift,htrial]
    have count : cost+k₁+k₂+3*w+5 = 2*w+2+(n+1)*(23*w+7) := by
      rw [hcost,s₁.2,s₂.2,Nat.add_mul]; omega
    cases take with
    | false =>
      simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,add_zero] at s₂ step
      obtain ⟨qeq,req⟩ := step shift (by omega) rfl
      exact ⟨qeq,req,count⟩
    | true =>
      simp only [Bool.toNat_true,Nat.mul_one] at s₂ step
      obtain ⟨qeq,req⟩ := step diff (by omega) (by omega)
      exact ⟨qeq,req,count⟩

#print axioms binaryDivision
end RestlessMatchings.Planning.BPMRuntime.Word
