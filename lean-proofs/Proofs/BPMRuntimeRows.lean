import Statements.BPMRuntimeRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

namespace RestlessMatchings.Planning.BPMRuntime
namespace Fraction

theorem ofRat_value (q : ℚ) : (ofRat q).value = q := Rat.num_div_den q

theorem ofNat_value (n : ℕ) : (ofNat n).value = n := by simp [ofNat, value]

theorem value_add {x y : Fraction} (hx : 0 < x.denominator) (hy : 0 < y.denominator) :
    (x.add y).value = x.value + y.value := by
  unfold value add
  push_cast
  field_simp [Nat.ne_of_gt hx, Nat.ne_of_gt hy] <;> ring

theorem value_sub {x y : Fraction} (hx : 0 < x.denominator) (hy : 0 < y.denominator) :
    (x.sub y).value = x.value - y.value := by
  unfold value sub
  push_cast
  field_simp [Nat.ne_of_gt hx, Nat.ne_of_gt hy] <;> ring

theorem value_mul {x y : Fraction} : (x.mul y).value = x.value * y.value := by
  simp only [value, mul, Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

theorem Fits.mono {x : Fraction} {a b : ℕ} (h : x.Fits a) (le : a ≤ b) : x.Fits b :=
  ⟨h.1, h.2.1.trans (Nat.pow_le_pow_right (by decide) le),
    h.2.2.trans (Nat.pow_le_pow_right (by decide) le)⟩

theorem Fits.mul {x y : Fraction} {a b : ℕ} (hx : x.Fits a) (hy : y.Fits b) :
    (x.mul y).Fits (a+b) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, ?_, ?_⟩
  · simpa only [Fraction.mul, Int.natAbs_mul, pow_add] using Nat.mul_le_mul hx.2.1 hy.2.1
  · simpa only [Fraction.mul, pow_add] using Nat.mul_le_mul hx.2.2 hy.2.2

private theorem cross_bound {x y : Fraction} {a b : ℕ} (hx : x.Fits a) (hy : y.Fits b) :
    (x.numerator * (y.denominator:ℤ)).natAbs + (y.numerator * (x.denominator:ℤ)).natAbs ≤
      2^(a+b+1) := by
  simp only [Int.natAbs_mul, Int.natAbs_natCast, pow_succ, pow_add, Nat.mul_two]
  exact Nat.add_le_add (Nat.mul_le_mul hx.2.1 hy.2.2) (by
    simpa only [Nat.mul_comm (2^b) (2^a)] using Nat.mul_le_mul hy.2.1 hx.2.2)

theorem Fits.add {x y : Fraction} {a b : ℕ} (hx : x.Fits a) (hy : y.Fits b) :
    (x.add y).Fits (a+b+1) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, (Int.natAbs_add_le ..).trans (cross_bound hx hy), ?_⟩
  exact ((hx.mul hy).mono (Nat.le_succ _)).2.2

theorem Fits.sub {x y : Fraction} {a b : ℕ} (hx : x.Fits a) (hy : y.Fits b) :
    (x.sub y).Fits (a+b+1) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, ?_, ((hx.mul hy).mono (Nat.le_succ _)).2.2⟩
  simpa only [Fraction.sub, sub_eq_add_neg, Int.natAbs_neg] using
    (Int.natAbs_add_le (x.numerator * (y.denominator:ℤ)) (-(y.numerator * (x.denominator:ℤ)))).trans
      (by simpa only [Int.natAbs_neg] using cross_bound hx hy)

theorem ofNat_fits (n b : ℕ) (hn : n ≤ 2^b) : (ofNat n).Fits b :=
  ⟨Nat.zero_lt_one, by simpa [ofNat] using hn, Nat.one_le_pow _ _ (by decide)⟩

end Fraction

theorem accumulate_spec (xs : List Fraction) (b : ℕ) (h : ∀ x ∈ xs, x.Fits b) :
    (accumulate xs).Fits (xs.length*(b+1)) ∧
      (accumulate xs).value = (xs.map Fraction.value).sum := by
  induction xs with
  | nil => exact ⟨Fraction.ofNat_fits 0 _ (by simp), by simp [accumulate, Fraction.ofNat_value]⟩
  | cons x xs ih =>
    have hx := h x (by simp)
    obtain ⟨hs, hv⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨(hx.add hs).mono (by simp [Nat.add_mul]; omega), ?_⟩
    simp only [accumulate, Fraction.value_add hx.1 hs.1, hv, List.map_cons, List.sum_cons]

theorem integerThresholdRows : IntegerThresholdRows := by
  intro s d b m c w v i hc hw hr hweight hv ht
  let terms := List.ofFn (rowTerm m v i)
  have hterm (j) : (rowTerm m v i j).Fits (3*b+1) :=
    ((hweight j).mul ((hv j).sub (hv i))).mono (by omega)
  have termValue (j) : (rowTerm m v i j).value = m.weight i j * (v j-v i) := by
    simp only [rowTerm, Fraction.value_mul, Fraction.value_sub (hv j).1 (hv i).1,
      Fraction.ofRat_value]
  have hterms : ∀ x ∈ terms, x.Fits (3*b+1) := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact hterm j
  have bounds (k : ℕ) : (accumulate (terms.drop k)).Fits ((s+1)*(3*b+2)) := by
    apply ((accumulate_spec _ _ (fun x hx => hterms x (List.mem_of_mem_drop hx))).1).mono
    simp [terms, Nat.sub_mul]
  have hD : (integerDrift m v i).Fits ((s+1)*(3*b+2)) := by simpa [terms, integerDrift] using bounds 0
  have driftValue : (integerDrift m v i).value = edgeDrift m v i := by
    rw [integerDrift, (accumulate_spec terms _ hterms).2]
    simp only [terms, List.map_ofFn, Function.comp_def, termValue, List.sum_ofFn, edgeDrift]
  refine ⟨bounds, driftValue, ?_, ?_⟩
  · intro t
    have left := (hc.add ((Fraction.ofNat_fits _ _ (ht t).2).mul hw)).sub hr
    exact (left.sub ((ht t).1.mul hD)).mono (by omega)
  · unfold integerThreshold thresholdFromDrift
    congr 1
    funext t
    let D := integerDrift m v i
    have hage := Fraction.ofNat_fits _ _ (ht t).2
    have prod := hage.mul hw
    have lhs := (hc.add prod).sub hr
    have rhs := (ht t).1.mul hD
    have hslack := lhs.sub rhs
    have val : (integerSlack m c w i D t).value =
        c + (m.age t:ℚ)*w - m.reward i - m.switch i t * edgeDrift m v i := by
      simp only [integerSlack, Fraction.value_sub lhs.1 rhs.1,
        Fraction.value_sub (hc.add prod).1 hr.1, Fraction.value_add hc.1 prod.1,
        Fraction.value_mul, Fraction.ofNat_value, Fraction.ofRat_value, D, driftValue]
    rw [← val]
    have denpos : (0:ℚ) < (integerSlack m c w i D t).denominator :=
      Nat.cast_pos.mpr hslack.1
    simp [Fraction.value, div_eq_zero_iff, denpos.ne', D]

#print axioms integerThresholdRows

end RestlessMatchings.Planning.BPMRuntime
