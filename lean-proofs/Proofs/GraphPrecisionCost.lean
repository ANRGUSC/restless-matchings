import Statements.GraphPrecisionCost
import Proofs.BPMRuntimeMatrix
import Proofs.PricePrecision

namespace RestlessMatchings.Planning.BPMRuntime
open LocalPlanner CorrectedPricing
open scoped BigOperators

private theorem fieldSize {n h : ℕ} (bound : n ≤ 2^h) : n.size ≤ h+1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Nat.two_pow_pos h
  omega

private theorem flow {s d : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d)) (i j) (t : Fin d) :
    occupationMatrix m.age (transitionEntry m) (some j) (some (i,t)) =
      -localEntry m 0 (some (i,t)) (.state j) := by
  by_cases eq : i=j
  · subst j
    have mask : ∀ k, (if i=k then 0 else m.weight i k) =
        m.weight i k - (if i=k then m.weight i k else 0) := by
      intro k; split <;> simp [*]
    simp [occupationMatrix,transitionEntry,localEntry,CostedLP.priceMatrix,LocalLP.row,mask,
      Finset.sum_sub_distrib]
    ring
  · simp [occupationMatrix,transitionEntry,localEntry,CostedLP.priceMatrix,LocalLP.row,eq,Ne.symm eq]

theorem graphPrecisionCost : GraphPrecisionCost := by
  intro n e h s d m hn he dims reward weight switch age
  let a := fun j => (m j).age
  let P := fun j => transitionEntry (m j)
  let f := matrixFieldWidth h h + 1
  let c := (h+1)*h+1
  let r := h+2
  let row := 1+(c+1)*f
  have entry (j i k) :
      (occupationMatrix (a j) (P j) i k).den.size ≤ f ∧
      (occupationMatrix (a j) (P j) i k).num.natAbs.size ≤ f := by
    have hf : 1 ≤ f := by dsimp [f]; omega
    have big : h+1 ≤ f := by dsimp [f,matrixFieldWidth]; omega
    cases i with
    | none =>
      cases k with
      | none => simpa [occupationMatrix] using And.intro hf hf
      | some pair =>
        obtain ⟨i,t⟩ := pair
        simpa [occupationMatrix,a] using And.intro hf ((fieldSize (age j t)).trans big)
    | some i =>
      cases k with
      | none => simp [occupationMatrix]; omega
      | some pair =>
        obtain ⟨l,t⟩ := pair
        have z : (Fraction.ofRat 0).Fits h := by
          exact (show (Fraction.ofRat 0).Fits 0 by unfold Fraction.Fits; decide).mono (Nat.zero_le _)
        have fit := (localMatrixEncoding _ _ h (m j) 0 z (reward j) (weight j) (switch j)
          (age j) (some (l,t)) (.state i)).2.2
        have b : matrixFieldWidth (s j) h ≤ matrixFieldWidth h h := by
          dsimp [matrixFieldWidth]
          exact Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.mul_le_mul_right (h+1) (Nat.succ_le_succ (dims j).1)) _) _
        have fit' := fit.mono b
        dsimp only [a,P]; rw [flow]
        simpa [f,Fraction.ofRat] using And.intro (fieldSize fit'.2.2) (fieldSize fit'.2.1)
  have rb (j i) : occupationRowBits (a j) (P j) i ≤ row := by
    let A := occupationMatrix (a j) (P j) i
    have rhs : (occupationRhs i).den.size ≤ 1 := by cases i <;> norm_num [occupationRhs]
    have sum : (∑ k, (A k).den.size) ≤ c*f := by
      have u := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => (entry j i k).1)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_prod,
        Fintype.card_fin,smul_eq_mul] at u
      exact u.trans (Nat.mul_le_mul_right f (Nat.succ_le_succ
        (Nat.mul_le_mul (Nat.succ_le_succ (dims j).1) (dims j).2)))
    have sup : Finset.univ.sup (fun k => (A k).num.natAbs.size) ≤ f :=
      Finset.sup_le fun k _ => (entry j i k).2
    change (occupationRhs i).den.size + (∑ k, (A k).den.size) + _ ≤ _
    dsimp only [row]; nlinarith only [rhs,sum,sup]
  have dim : max 1 (Finset.univ.sup fun j => Fintype.card (Fin (s j+1))+1) ≤ r := by
    apply max_le (by dsimp [r]; omega)
    apply Finset.sup_le; intro j _
    simpa [r] using Nat.succ_le_succ (Nat.succ_le_succ (dims j).1)
  have rows : Finset.univ.sup (fun j => Finset.univ.sup (occupationRowBits (a j) (P j))) ≤ row :=
    Finset.sup_le fun j _ => Finset.sup_le fun i _ => rb j i
  have rewards : (∑ j, ∑ i, ((m j).reward i).den.size) ≤ h*(h+1)*(h+1) := by
    have per (j) : (∑ i, ((m j).reward i).den.size) ≤ (h+1)*(h+1) := by
      have bnd := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => fieldSize (n:=((m j).reward i).den) (reward j i).2.2)
      simpa using bnd.trans (by simpa using Nat.mul_le_mul_right (h+1) (Nat.succ_le_succ (dims j).1))
    have full := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => per j)
    simpa [Nat.mul_assoc] using full.trans (by simpa using Nat.mul_le_mul_right ((h+1)*(h+1)) he)
  have bound := (pricePrecision e n e _ _ a P (fun j => (m j).reward)).1
  apply bound.trans
  apply Nat.pow_le_pow_right Nat.zero_lt_two
  dsimp only [uniformPriceBits]
  apply Nat.mul_le_mul hn
  have nsz : n.size ≤ h+1 := (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans (by omega)
  have dsz := (Nat.size_le.mpr Nat.lt_two_pow_self).trans dim
  have esz : (1+e).size ≤ h+2 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add nsz rewards)
    (Nat.mul_le_mul (Nat.mul_le_mul he dim) (Nat.add_le_add (dsz.trans (Nat.le_succ _)) rows))) esz

#print axioms graphPrecisionCost
end RestlessMatchings.Planning.BPMRuntime
