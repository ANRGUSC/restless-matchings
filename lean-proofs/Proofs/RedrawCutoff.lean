import Statements.RedrawCutoff
import Mathlib.Tactic.Linarith

namespace RestlessMatchings

theorem redrawCutoff : RedrawCutoff := by
  classical
  intro ρ T hρ hρ' hT
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT'
  have hgap := sub_pos.mpr hρ'
  let x := Real.log T / (1 - ρ)
  have hx : 0 ≤ x := div_nonneg (Real.log_nonneg hT') hgap.le
  let m := ⌊x⌋₊ + 1
  have hm : (m : ℝ) = (⌊x⌋₊ : ℝ) + 1 := by simp [m]
  have hxm : Real.log T / (1 - ρ) ≤ (m : ℝ) := by
    rw [hm]
    exact (Nat.lt_floor_add_one x).le
  have hbase : ρ ≤ Real.exp (ρ-1) := by linarith [Real.add_one_le_exp (ρ-1)]
  have hpow : ρ ^ m ≤ 1 / (T : ℝ) := by
    calc
      _ ≤ (Real.exp (ρ-1)) ^ m := pow_le_pow_left₀ hρ hbase m
      _ = Real.exp ((m : ℝ) * (ρ-1)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-Real.log T) := Real.exp_le_exp.mpr (by
        linarith [(div_le_iff₀ hgap).mp hxm])
      _ = _ := by rw [Real.exp_neg, Real.exp_log hTpos, one_div]
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ρ ^ d ≤ 1 / (T : ℝ) := ⟨m, Nat.succ_le_succ (Nat.zero_le _), hpow⟩
  let D := Nat.find hex
  have hD := Nat.find_spec hex
  refine ⟨D, hD.1, hD.2, fun d hd ht => Nat.find_min' hex ⟨hd, ht⟩, ?_⟩
  have hDm : D ≤ m := Nat.find_min' hex ⟨Nat.succ_le_succ (Nat.zero_le _), hpow⟩
  calc
    (D : ℝ) ≤ m := by exact_mod_cast hDm
    _ ≤ 1+x := by rw [hm]; linarith [Nat.floor_le hx]
    _ = _ := by simp [x, div_eq_inv_mul]

#print axioms redrawCutoff

end RestlessMatchings
