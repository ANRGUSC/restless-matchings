import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Statements.BPMRuntimeRows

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

end RestlessMatchings.Planning.BPMRuntime
