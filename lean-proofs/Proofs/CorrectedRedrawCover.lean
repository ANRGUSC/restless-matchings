import Statements.CorrectedRedraw
import Proofs.RedrawAsymptotics

namespace RestlessMatchings.RedrawRegret
open Filter Asymptotics MainRegret
noncomputable section

theorem cubicCover_spec (n T : ℕ) (hn : 0 < n) :
    CoverQualifies n T (cubicCover n T) ∧ ∀ k, CoverQualifies n T k → cubicCover n T ≤ k := by
  classical
  let x := T^2*coverLog T
  have ex : ∃ k, CoverQualifies n T k := by
    refine ⟨x+1,Nat.succ_pos _,?_⟩
    change x ≤ n^2*(x+1)^3
    have h1 : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
    calc
      x ≤ (x+1)^3 := by
        exact (Nat.le_succ x).trans (by simpa using (Nat.pow_le_pow_right (Nat.succ_pos x) (show 1≤3 by decide)))
      _ ≤ n^2*(x+1)^3 := Nat.le_mul_of_pos_left _ h1
  simp only [cubicCover,dif_pos ex]
  exact ⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩

theorem redrawGrowth_cube (T : ℕ) (hl : 0 ≤ Real.log T) :
    (redrawGrowth T)^3 = (T:ℝ)^2*Real.log T := by
  rw [redrawGrowth,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    ← Real.rpow_mul_natCast hl]
  norm_num

/-- The cubic test puts q within constant factors of T^(2/3)(log T)^(1/3).
The lower estimate is used for the statistical term, the upper one for the cover. -/
theorem cubicCover_estimates (n : ℕ) (hn : 0 < n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℕ in atTop, 1 ≤ redrawGrowth T ∧ 1 ≤ Real.log T ∧
      redrawGrowth T ≤ n*(cubicCover n T:ℝ) ∧ (cubicCover n T:ℝ) ≤ K*redrawGrowth T := by
  let A := 2 + 1/Real.log 2
  have hl2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have ha : 1 ≤ A := by dsimp only [A]; linarith [one_div_pos.mpr hl2]
  refine ⟨A+1,by linarith,?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop 1] with T hl ht
  let g := redrawGrowth T
  let q := cubicCover n T
  let l := Real.log T
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl' : 1 ≤ l := hl
  have hg : 1 ≤ g := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow ht' (by norm_num)) (Real.one_le_rpow hl (by norm_num))
  have hcube : g^3 = (T:ℝ)^2*l := redrawGrowth_cube T (zero_le_one.trans hl)
  have logeq : Real.log (2*(T:ℝ))/Real.log 2 = 1+l/Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by linarith only [ht'] : (T:ℝ)≠0),add_div,div_self hl2.ne']
  have denom : 1 ≤ (1:ℝ)/Real.log 2 := (one_le_div hl2).mpr (by linarith)
  have hlow : l ≤ (coverLog T:ℝ) := by
    calc
      l ≤ 1+l/Real.log 2 := by
        have h := mul_le_mul_of_nonneg_left denom (zero_le_one.trans hl')
        linarith [show l*(1/Real.log 2)=l/Real.log 2 by ring]
      _ ≤ _ := logeq ▸ Nat.le_ceil _
  have hupp : (coverLog T:ℝ) ≤ A*l := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 1+l/Real.log 2 by positivity)
    change (↑⌈Real.log (2*(T:ℝ))/Real.log 2⌉₊ : ℝ) ≤ _
    rw [logeq]
    dsimp only [A]
    linarith [show (1/Real.log 2)*l=l/Real.log 2 by ring]
  have qtest := (cubicCover_spec n T hn).1.2
  have qtest' : (T:ℝ)^2*(coverLog T:ℝ) ≤ (n:ℝ)^2*(q:ℝ)^3 := by exact_mod_cast qtest
  have lower : g ≤ n*(q:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by linarith : 0 ≤ g) (by positivity : 0 ≤ (n:ℝ)*q) (by decide : 3≠0)).mp
    rw [hcube,mul_pow]
    calc
      _ ≤ (T:ℝ)^2*(coverLog T:ℝ) := by gcongr
      _ ≤ (n:ℝ)^2*(q:ℝ)^3 := qtest'
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hn' (by decide : 2≤3)) (by positivity)
  let k := ⌈A*g⌉₊
  have hk : A*g ≤ (k:ℝ) := Nat.le_ceil _
  have hk1 : 1 ≤ (k:ℝ) := (one_le_mul_of_one_le_of_one_le ha hg).trans hk
  have hkq : CoverQualifies n T k := by
    refine ⟨by exact_mod_cast hk1,?_⟩
    have hA3 : A ≤ A^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg A),sq_nonneg (A-1)]
    have h : (T:ℝ)^2*(coverLog T:ℝ) ≤ (n:ℝ)^2*(k:ℝ)^3 := by
      calc
        _ ≤ (T:ℝ)^2*(A*l) := by gcongr
        _ = A*g^3 := by rw [hcube]; ring
        _ ≤ A^3*g^3 := mul_le_mul_of_nonneg_right hA3 (by positivity)
        _ = (A*g)^3 := by ring
        _ ≤ (k:ℝ)^3 := by gcongr
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg ((n:ℝ)-1)])
    exact_mod_cast h
  have hqk : (q:ℝ) ≤ k := by exact_mod_cast (cubicCover_spec n T hn).2 k hkq
  have hk' : (k:ℝ) < A*g+1 := Nat.ceil_lt_add_one (by positivity)
  exact ⟨hg,hl,lower,by linarith⟩

#print axioms cubicCover_spec
#print axioms cubicCover_estimates
end
end RestlessMatchings.RedrawRegret
