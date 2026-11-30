import Statements.RedrawRuntimeRelaxation
import Proofs.RedrawRuntime

namespace RestlessMatchings.RedrawRuntime

theorem numericalCutoff : NumericalCutoff := by
  intro a b T hab ht
  let k := Nat.clog 2 (2*T)
  let L := (1 - (a:ℝ)/b)⁻¹
  have pos : 0 < L := by
    apply inv_pos.mpr
    exact sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr (by omega : 0 < b))).mpr (by exact_mod_cast hab))
  have hl : Real.log (T:ℝ) ≤ (k:ℝ) := by
    have up : T ≤ 2^k := (show T ≤ 2*T by omega).trans (Nat.le_pow_clog Nat.one_lt_two _)
    have cast : (T:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast up
    have low := Real.log_le_log (Nat.cast_pos.mpr ht) cast
    rw [Real.log_pow] at low
    exact low.trans (by
      have h2 : Real.log 2 ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      simpa using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k : (0:ℝ)≤k))
  have numerical := (cutoffAndEmpiricalEncoding.1 a b T hab ht).2.2.2.2.1
  have first : L * Real.log (T:ℝ) ≤ L*k := mul_le_mul_of_nonneg_left hl pos.le
  have second : L*(k:ℝ) ≤ (⌈L⌉₊:ℝ)*k := mul_le_mul_of_nonneg_right (Nat.le_ceil L) (Nat.cast_nonneg k)
  have final : 1+L*Real.log (T:ℝ) ≤ 1+(⌈L⌉₊:ℝ)*k := by linarith only [first,second]
  have all := numerical.trans final
  exact_mod_cast all

#print axioms numericalCutoff

theorem cutoffByParameters (ρ : ℚ) (T : ℕ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hT : 0 < T) :
    (executableCutoff ρ.num.natAbs ρ.den T).1 ≤ relaxationBudget ρ T := by
  have eq := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h0)
  have cast : (ρ.num.natAbs:ℚ)=(ρ.num:ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun i : ℤ => (i:ℚ)) eq
  have ratio : (ρ.num.natAbs:ℚ)/ρ.den=ρ := by rw [cast,Rat.num_div_den]
  have lo : ρ.num.natAbs < ρ.den := by
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr ρ.den_pos)).mp (ratio.trans_lt h1)
  have eqr : (ρ.num.natAbs:ℝ)/ρ.den=(ρ:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_natCast] using congrArg (fun q : ℚ => (q:ℝ)) ratio
  simpa only [relaxationBudget,eqr] using numericalCutoff ρ.num.natAbs ρ.den T lo hT

#print axioms cutoffByParameters
end RestlessMatchings.RedrawRuntime
