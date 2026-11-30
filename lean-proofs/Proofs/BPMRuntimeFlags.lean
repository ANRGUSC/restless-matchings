import Statements.BPMRuntimeFlags
import Proofs.BPMRuntimeExtraction

namespace RestlessMatchings.Planning.BPMRuntime

private theorem signedWord (a z m : ℤ) (ha : 0 ≤ a) (bound : a < 2*m)
    (small : |z| < m) (h : 2*m ∣ a-z) : m ≤ a ↔ z<0 := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨lo,hi⟩ := abs_lt.mp small
  have mp : 0 < m := (abs_nonneg z).trans_lt small
  have ks : 0 ≤ k ∧ k ≤ 1 := by
    constructor
    · by_contra! neg
      have h := mul_nonpos_of_nonneg_of_nonpos mp.le (show k+1 ≤ 0 by omega)
      nlinarith
    · by_contra! large
      have h := mul_nonneg mp.le (show 0 ≤ k-2 by omega)
      nlinarith
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simp at hk <;> omega

theorem slotFlagCost : SlotFlagCost := by
  intro s d b m c q v i hq hc qfit hr hw hv ht w z l x half states hz hl hx hh inputs
  have dr := drift_spec hz hl states (fun j => Fraction.ofRat (m.weight i j))
    (fun j => Fraction.ofRat (v j)) inputs (List.finRange (s+1))
  simp only [List.finRange,List.map_ofFn,List.length_ofFn,Function.comp_def] at dr
  let f := integerDrift m v i
  let y := wordDrift z l (List.ofFn states)
  change y.1.Encodes f ∧ y.2 ≤ _ at dr
  have hs := integerThresholdRows s d b m c q v i hc qfit hr hw hv ht
  have fit : f.Fits ((s+1)*(3*b+2)) := by simpa [f,integerDrift] using hs.1 0
  have width : 2^w = 2*2^(w-1) := by
    have eq : w=(w-1)+1 := by dsimp [w]
    conv_lhs => rw [eq,pow_succ] <;> try rw [Nat.mul_comm]
  have less : f.numerator.natAbs < 2^(w-1) := fit.2.1.trans_lt
    (Nat.pow_lt_pow_right (by decide) (by dsimp [w]; omega))
  have Z : (2*(2^(w-1):ℤ)) ∣ (y.1.num.value:ℤ)-f.numerator := by
    have eq : (2:ℤ)^w = 2*2^(w-1) := by exact_mod_cast width
    rw [←eq]; exact dr.1.1
  have number := signedWord y.1.num.value f.numerator (2^(w-1)) (by positivity)
    (by exact_mod_cast (word_bound y.1.num).trans_eq width)
    (by simpa only [←Int.natCast_natAbs] using (show (f.numerator.natAbs:ℤ) < 2^(w-1) by exact_mod_cast less)) Z
  have flag : half.value ≤ y.1.num.value ↔ edgeDrift m v i < 0 := by
    have fd : (0:ℚ)<f.denominator := by exact_mod_cast fit.1
    rw [← hs.2.1]
    change half.value ≤ _ ↔ (f.numerator:ℚ)/f.denominator < 0
    rw [div_lt_iff₀ fd,zero_mul,hh]
    exact_mod_cast number
  have qn := Rat.num_nonneg.mpr hq
  have room : q.num.natAbs < 2^w := qfit.2.1.trans_lt
    (Nat.pow_lt_pow_right (by decide) (by dsimp [w]; omega))
  have encoded : x.num.value = q.num.natAbs := by
    have eq := Nat.modEq_iff_dvd.mpr (show (2^w:ℤ) ∣ (x.num.value:ℤ)-(q.num.natAbs:ℤ) by
      rw [Int.natCast_natAbs,abs_of_nonneg qn]; exact hx.1)
    exact eq.symm.eq_of_lt_of_lt (word_bound _) room
  have qsign : x.num.value=0 ↔ q=0 := by simp [encoded]
  have out := (word_compare y.1.num half).1
  have ztest := (Word.binaryArithmetic w x.num x.num).2.2.2.2.2.2
  change (!x.num.isZero.1) = _ ∧ (y.1.num.atLeast half).1 = _ ∧ _
  refine ⟨?_,?_,?_⟩
  · by_cases q0 : q=0
    · have eq := qsign.mpr q0
      simp [ztest.1,eq,q0]
    · have ne := mt qsign.mp q0
      have yes : x.num.isZero.1=false := Bool.eq_false_iff.mpr (mt ztest.1.mp ne)
      simp [yes,lt_of_le_of_ne hq (Ne.symm q0)]
  · rw [out]; by_cases yes : edgeDrift m v i < 0
    · exact (decide_eq_true (flag.mpr yes)).trans (decide_eq_true yes).symm
    · exact (decide_eq_false (mt flag.mp yes)).trans (decide_eq_false yes).symm
  · change y.2+(y.1.num.atLeast half).2+x.num.isZero.2+2 ≤ _
    have cmp := (word_compare y.1.num half).2
    have zero := ztest.2
    have cost := dr.2
    dsimp only [wordPrimitiveBudget] at *
    omega

#print axioms slotFlagCost
end RestlessMatchings.Planning.BPMRuntime
