import Statements.BPMRuntimeMarshal
import Proofs.BPMRuntimeMatrixCost

namespace RestlessMatchings.Planning.BPMRuntime

private theorem unpack {w} {k : ℕ} (a : Word w) (small : k < 2^w)
    (mod : (2^w:ℤ) ∣ (a.value:ℤ)-k) : a.value=k := by
  have eq : Nat.ModEq (2^w) k a.value := Nat.modEq_iff_dvd.mpr (by exact_mod_cast mod)
  exact (eq.eq_of_lt_of_lt small (word_bound a)).symm

theorem signedParts_correct {b : ℕ} (a : EncodedFraction (b+2)) (f : Fraction)
    (h : a.Encodes f) (fits : f.Fits b) :
    let w := b+2
    let out := signedParts (Word.ofNat w (2^(b+1))) a
    signedInteger out.1 = f.numerator ∧ out.1.2.2.value = f.denominator ∧
      out.2 ≤ 28*w+9 := by
  intro w out
  let high := Word.ofNat w (2^(b+1))
  have hpos := Nat.two_pow_pos b
  have half : 2^(b+1) = 2^b*2 := pow_succ ..
  have full : 2^w = 2^(b+1)*2 := pow_succ ..
  have hh : high.value = 2^(b+1) := fromNat_exact (by omega)
  have maxVal : f.numerator.natAbs < 2^w := by have := fits.2.1; omega
  have den := unpack a.den (show f.denominator < 2^w by have := fits.2.2; omega) h.2
  have compare := word_compare a.num high
  have fee := (Word.binaryArithmetic w (Word.zero w) a.num).2.2.2.2.1
  by_cases neg : f.numerator < 0
  · have cand : f.numerator.natAbs > 0 := Int.natAbs_pos.mpr (ne_of_lt neg)
    have ecast : (f.numerator.natAbs:ℤ) = -f.numerator := by
      rw [Int.natCast_natAbs,abs_of_neg neg]
    have encoded : a.num.value = 2^w-f.numerator.natAbs := by
      apply unpack (w:=w) _ (by omega)
      have le := maxVal.le
      rw [Nat.cast_sub le, Nat.cast_pow, Nat.cast_ofNat,ecast,sub_neg_eq_add]
      rw [show (a.num.value:ℤ) - (2^w + f.numerator) = ((a.num.value:ℤ)-f.numerator) - 2^w by ring]
      exact dvd_sub h.1 (dvd_refl _)
    have sig : (a.num.atLeast high).1 = true := by
      rw [compare.1,hh,encoded,decide_eq_true_eq]; have := fits.2.1; omega
    have magnitude : ((Word.zero w).minus a.num).1.value = f.numerator.natAbs := by
      apply unpack _ maxVal
      have diff := (Word.binaryArithmetic w (Word.zero w) a.num).2.1
      rw [Word.zero_value,Nat.cast_zero,zero_sub,sub_neg_eq_add,encoded,Nat.cast_sub maxVal.le,
        Nat.cast_pow,Nat.cast_ofNat] at diff
      convert dvd_sub diff (dvd_refl (2^w:ℤ)) using 1 <;> ring
    change signedInteger (signedParts high a).1 = _ ∧ (signedParts high a).1.2.2.value = f.denominator ∧ (signedParts high a).2 ≤ _
    simp only [signedParts,sig,↓reduceIte,signedInteger,magnitude,ecast,neg_neg,den,true_and]
    omega
  · have ecast := Int.natAbs_of_nonneg (le_of_not_gt neg)
    have encoded := unpack a.num maxVal (by rw [ecast]; exact h.1)
    have sig : (a.num.atLeast high).1 = false := by
      rw [compare.1,hh,encoded,decide_eq_false_iff_not]; have := fits.2.1; omega
    change signedInteger (signedParts high a).1 = _ ∧ (signedParts high a).1.2.2.value = f.denominator ∧ (signedParts high a).2 ≤ _
    simp only [signedParts,sig,Bool.false_eq_true,↓reduceIte,signedInteger,encoded,ecast,den,true_and]
    omega

#print axioms signedParts_correct
end RestlessMatchings.Planning.BPMRuntime
