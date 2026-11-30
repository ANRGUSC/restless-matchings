import Statements.BPMRuntimeMatrix
import Proofs.BPMRuntimeRows
import Mathlib.Algebra.BigOperators.Fin

namespace RestlessMatchings.Planning.BPMRuntime
open scoped BigOperators

theorem fraction_canonical_fits {x : Fraction} {b} (h : x.Fits b) :
    (Fraction.ofRat x.value).Fits b := by
  have pos : (0:ℤ) < x.denominator := Int.natCast_pos.mpr h.1
  have val : x.value = Rat.divInt x.numerator (x.denominator : ℤ) := by
    simp [Fraction.value, Rat.divInt_eq_div]
  change 0 < x.value.den ∧ x.value.num.natAbs ≤ 2^b ∧ x.value.den ≤ 2^b
  refine ⟨x.value.den_pos,?_,?_⟩
  · rw [val,Rat.num_divInt,Int.sign_eq_one_of_pos pos,one_mul]
    exact (Int.natAbs_ediv_le_natAbs ..).trans h.2.1
  · rw [val,Rat.den_divInt,if_neg pos.ne',Int.natAbs_natCast]
    exact (Nat.div_le_self ..).trans h.2.2

theorem localMatrixEncoding : LocalMatrixEncoding := by
  intro s d b m c hc hr hw hf ha row col
  let B := matrixFieldWidth s b
  have he (i) := accumulate_spec (List.ofFn fun j => Fraction.ofRat (m.weight i j)) b (by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact hw i j)
  have zeroFits : (Fraction.ofNat 0).Fits ((s+1)*(b+1)) := Fraction.ofNat_fits _ _ (Nat.zero_le _)
  have facts : (integerEntry m c row col).value = localEntry m c row col ∧
      (integerEntry m c row col).Fits B := by
    cases row with
    | none =>
      cases col with
      | price =>
        refine ⟨Fraction.ofRat_value (-1),?_⟩
        exact (show (Fraction.ofRat (-1)).Fits 0 from by unfold Fraction.Fits; decide).mono (Nat.zero_le _)
      | state j => exact ⟨Fraction.ofNat_value 0,Fraction.ofNat_fits 0 _ (Nat.zero_le _)⟩
      | rhs => exact ⟨Fraction.ofNat_value 0,Fraction.ofNat_fits 0 _ (Nat.zero_le _)⟩
    | some p =>
      obtain ⟨i,t⟩ := p
      cases col with
      | price =>
        refine ⟨by simp [integerEntry,Fraction.value,localEntry,CostedLP.priceMatrix,LocalLP.row],?_⟩
        exact (show (⟨-(m.age t:ℤ),1⟩ : Fraction).Fits b from
          ⟨Nat.zero_lt_one,by simpa only [Int.natAbs_neg,Int.natAbs_natCast] using ha t,
            Nat.one_le_pow _ _ (by decide)⟩).mono (by dsimp [B,matrixFieldWidth]; omega)
      | rhs =>
        refine ⟨?_, (hc.sub (hr i)).mono (by dsimp [B,matrixFieldWidth]; omega)⟩
        simp [integerEntry,Fraction.value_sub hc.1 (hr i).1,Fraction.ofRat_value,
          localEntry,CostedLP.priceRhs,LocalLP.row]
      | state j =>
        let sum := accumulate (List.ofFn fun k => Fraction.ofRat (m.weight i k))
        have fits : sum.Fits ((s+1)*(b+1)) := by simpa [sum] using (he i).1
        have val : sum.value = ∑ k, m.weight i k := by
          simpa only [sum,List.map_ofFn,Function.comp_def,Fraction.ofRat_value,List.sum_ofFn] using (he i).2
        let a := if j=i then sum else Fraction.ofNat 0
        have fitA : a.Fits ((s+1)*(b+1)) := by dsimp [a]; split <;> assumption
        have valA : a.value = if j=i then ∑ k, m.weight i k else 0 := by
          by_cases h : j=i <;> simp [a,h,val,Fraction.ofNat_value]
        change ((Fraction.ofRat (m.switch i t)).mul ((Fraction.ofRat (m.weight i j)).sub a)).value =
          _ ∧ _
        refine ⟨?_,((hf i t).mul ((hw i j).sub fitA)).mono (by dsimp [B,matrixFieldWidth]; omega)⟩
        simp [Fraction.value_mul,Fraction.value_sub (hw i j).1 fitA.1,valA,Fraction.ofRat_value,
          localEntry,CostedLP.priceMatrix,LocalLP.row]
  exact ⟨facts.1,facts.2,facts.1 ▸ fraction_canonical_fits facts.2⟩

#print axioms localMatrixEncoding

end RestlessMatchings.Planning.BPMRuntime
