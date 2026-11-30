import OAI.Optimization.LinearProgramming.Specification
import Proofs.BPMRuntimeMatrix

namespace RestlessMatchings.NativeSolver
open OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.RAM
open Planning Planning.BPMRuntime CostedLP

private theorem fieldDigits {q : ℚ} {B : ℕ} (h : (Fraction.ofRat q).Fits B) :
    ratBits q ≤ 3+2*B := by
  have mono : Monotone Nat.log2 := by
    intro a b hab; simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hab
  have hn := mono h.2.1
  have hd := mono h.2.2
  simp only [Fraction.ofRat,Nat.log2_two_pow] at hn hd
  unfold ratBits; omega

private theorem priceTapeBound (xs : List ℚ) (b : ℕ) (h : ∀ x ∈ xs, ratBits x ≤ b) :
    totalBits xs ≤ xs.length*b := by
  induction xs with
  | nil => simp [totalBits]
  | cons a xs ih =>
    have tail := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have head := h a List.mem_cons_self
    simp only [totalBits,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

/-- Polynomial bit length of the complete serialized edge LP query on
the native solver. R and V may carry any supplied row/column enumeration. -/
theorem nativePricingInputSize {s d b R V : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d))
    (c : ℚ) (rows : Option (Fin (s+1) × Fin d) ≃ Fin R) (cols : Option (Fin (s+1)) ≃ Fin V)
    (hc : (Fraction.ofRat c).Fits b) (hr : ∀ i, (Fraction.ofRat (m.reward i)).Fits b)
    (hw : ∀ i j, (Fraction.ofRat (m.weight i j)).Fits b)
    (hf : ∀ i t, (Fraction.ofRat (m.switch i t)).Fits b) (ha : ∀ t, m.age t ≤ 2^b) :
    let input := lpInput ((priceMatrix m c).submatrix rows.symm cols.symm)
      (priceRhs m c ∘ rows.symm) ++ List.ofFn (minimize none ∘ cols.symm)
    input.length = R*V+R+V ∧ totalBits input ≤ (R*V+R+V)*(3+2*matrixFieldWidth s b) := by
  intro input
  have len : input.length = R*V+R+V := by
    simp [input,lpInput,List.length_flatten,Function.comp_def,List.map_ofFn,Nat.add_assoc]
  have entry (r col) := fieldDigits (localMatrixEncoding s d b m c hc hr hw hf ha r col).2.2
  refine ⟨len,(priceTapeBound input _ ?_).trans_eq (congrArg (· * _) len)⟩
  intro a ha
  simp only [input,lpInput,List.mem_append,List.mem_flatten,List.mem_ofFn] at ha
  rcases ha with ((⟨l,⟨i,rfl⟩,hl⟩ | ⟨i,rfl⟩) | ⟨j,rfl⟩)
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
    change ratBits (priceMatrix m c (rows.symm i) (cols.symm j)) ≤ _
    cases eqcol : cols.symm j with
    | none => exact entry (rows.symm i) .price
    | some k => exact entry (rows.symm i) (.state k)
  · exact entry (rows.symm i) .rhs
  · dsimp only [Function.comp_apply,CostedLP.minimize]
    split
    · exact (by decide : ratBits (-1) ≤ 3).trans (Nat.le_add_right _ _)
    · exact (by decide : ratBits 0 ≤ 3).trans (Nat.le_add_right _ _)

#print axioms nativePricingInputSize

end RestlessMatchings.NativeSolver
