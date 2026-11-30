import Statements.CorrectedPricing
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace RestlessMatchings.CorrectedPricing
open Matrix
open scoped BigOperators

private theorem separation {p q : ℚ} (hpq : p ≠ q) :
    1 / ((p.den : ℝ)*q.den) ≤ |(p:ℝ)-q| := by
  have hd : 0 < (p.den:ℝ)*(q.den:ℝ) := by positivity
  have he : ((p:ℝ)-q)*(p.den*q.den) =
      ((p.num*(q.den:ℤ)-q.num*(p.den:ℤ) : ℤ):ℝ) := by
    push_cast
    rw [Rat.cast_def p, Rat.cast_def q]
    field_simp
  apply (div_le_iff₀ hd).mpr
  rw [← abs_of_pos hd, ← abs_mul, he]
  exact_mod_cast Int.one_le_abs (sub_ne_zero_of_ne (mt Rat.eq_iff_mul_eq_mul.mpr hpq))

theorem exactPriceReconstruction : ExactPriceReconstruction := by
  intro J x p hp hx
  have hJ : 0 < (J:ℝ) := by exact_mod_cast p.pos.trans_le hp
  have hp' : (p.den:ℝ) ≤ J := by exact_mod_cast hp
  constructor
  · apply Real.exists_rat_eq_convergent (ξ := x)
    apply hx.trans_lt
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith [sq_le_sq' (by linarith : -(J:ℝ) ≤ (p.den:ℝ)) hp',sq_pos_of_pos hJ]
  · intro q hq hnear
    by_contra hne
    have hden : (q.den:ℝ) * (p.den:ℝ) ≤ (J:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul (Nat.cast_le.mpr hq) hp' (by positivity) hJ.le
    have low := (one_div_le_one_div_of_le (by positivity) hden).trans (separation hne)
    have high := abs_sub_le (q:ℝ) x (p:ℝ)
    rw [abs_sub_comm (q:ℝ) x] at high
    have bounds := low.trans (high.trans (add_le_add hnear hx))
    field_simp at bounds
    nlinarith

private theorem determinantBound (n B : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (bound : ∀ i j, (A i j).natAbs ≤ B) :
    A.det.natAbs ≤ (n*B)^n := by
  have entry (i j) : |A i j| ≤ (B:ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast bound i j
  have total : |A.det| ≤ (Nat.factorial n : ℤ)*(B:ℤ)^n := by
    simpa [nsmul_eq_mul] using (Matrix.det_le (abv := AbsoluteValue.abs) entry)
  rw [Int.abs_eq_natAbs] at total
  rw [mul_pow]
  exact (show A.det.natAbs ≤ n.factorial*B^n by exact_mod_cast total).trans
    (Nat.mul_le_mul_right _ (Nat.factorial_le_pow n))

theorem integerPriceSystem : IntegerPriceSystem := by
  intro n B A b entries nonsing
  have bound := determinantBound n B A entries
  refine ⟨bound, ?_⟩
  intro x system i
  let num := (A.adjugate *ᵥ b) i
  let q := Rat.divInt num A.det
  have dvd : q.den ∣ A.det.natAbs := by
    apply Int.natCast_dvd_natCast.mp
    exact Int.dvd_natAbs.mpr (Rat.den_dvd num A.det)
  refine ⟨q, ?_, dvd, (Nat.le_of_dvd (Int.natAbs_pos.mpr nonsing) dvd).trans bound⟩
  have h := congrFun (congrArg (fun v => A.adjugate.map (Int.cast : ℤ → ℝ) *ᵥ v) system) i
  have prod : A.adjugate.map (Int.cast : ℤ → ℝ) * A.map (Int.cast : ℤ → ℝ) =
      (A.det:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    calc
      _ = (A.adjugate*A).map (Int.cast : ℤ → ℝ) :=
        (Matrix.map_mul (L := A.adjugate) (M := A) (f := Int.castRingHom ℝ)).symm
      _ = _ := by
        rw [Matrix.adjugate_mul]
        ext j k
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        split <;> simp
  try dsimp only at h
  rw [Matrix.mulVec_mulVec, prod, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  have eq : (A.det:ℝ)*x i = (num:ℝ) := by
    simpa [num,Matrix.mulVec,dotProduct] using h
  rw [show (q : ℝ) = (num:ℝ)/(A.det:ℝ) from Rat.cast_divInt num A.det]
  apply (div_eq_iff (by exact_mod_cast nonsing : (A.det:ℝ) ≠ 0)).mpr
  linarith [mul_comm (A.det:ℝ) (x i)]

#print axioms exactPriceReconstruction
#print axioms integerPriceSystem
end RestlessMatchings.CorrectedPricing
