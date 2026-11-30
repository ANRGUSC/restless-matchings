import Statements.RedrawAsymptotics
import Proofs.UniformRedraw
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace RestlessMatchings.RedrawRegret
open Filter Asymptotics MainRegret
noncomputable section

theorem redrawGrowth_sublinear : redrawGrowth =o[atTop] fun n : ℕ => (n:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (1/3:ℝ) (show 0 < (1/3:ℝ) by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have p := (isBigO_refl (fun n : ℕ => (n:ℝ)^(2/3:ℝ)) atTop).mul_isLittleO h
  apply p.congr_right
  intro n
  change (n:ℝ)^(2/3:ℝ)*(n:ℝ)^(1/3:ℝ) = n
  rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num)]
  norm_num

theorem redrawAsymptotics : RedrawAsymptotics := by
  intro m n D p₀ ρ hm hn hD hp hρ hρ'
  let a := redrawA m n
  let C := redrawC p₀ ρ
  let Λ := (1-ρ)⁻¹
  let E := (Fintype.card (Edge m n):ℝ)
  let A := 4*E*D
  let Y := (D:ℝ)+Real.log A+1
  let k := 12*(m:ℝ)*C*Λ
  let d := a*k^2*Y/p₀
  let const := (m:ℝ)*C+4/3+(E*Λ+m*E/p₀)/3+E*(2+2/p₀)+m
  let K := 2*d^(1/3:ℝ)+a*(32*p₀⁻¹*Y+3)+const
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have he : 1 ≤ E := by
    dsimp only [E]
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast Nat.mul_pos hm hn
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [mul_le_mul_of_nonneg_right he (zero_le_one.trans hD')]
  have hlogA := Real.log_nonneg hA
  have ha : 0 < a := by dsimp [a,redrawA]; positivity
  have hΛ : 0 < Λ := inv_pos.mpr (sub_pos.mpr hρ')
  have hC : 0 < C := by change 0 < (1+Λ)/3+1/p₀; positivity
  have hY : 0 < Y := by dsimp only [Y]; linarith
  have hk : 0 < k := by dsimp only [k]; positivity
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hconst : 0 ≤ const := by
    have hE := zero_le_one.trans he
    dsimp only [const]; positivity
  let rate := fun T => redrawRate m n D T p₀ ρ
  let q := fun T => redrawQ m n D T p₀ ρ
  have joint : ∀ᶠ T : ℕ in atTop, 0 ≤ rate T ∧ rate T ≤ K*redrawGrowth T ∧
      a*((q T:ℝ)+1) ≤ rate T := by
    filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
      eventually_ge_atTop 1] with T hlog hT
    let g := Real.log T
    let X := redrawLog m n D T
    let b := redrawB m n D T p₀ ρ
    let qmin := ⌈32*p₀⁻¹*X⌉₊
    have hg : 1 ≤ g := hlog
    have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
    have hX : X = Real.log A + g := by
      change Real.log (A/(T:ℝ)⁻¹) = _
      rw [div_inv_eq_mul,Real.log_mul (by linarith only [hA] : A ≠ 0) ht.ne']
    have hX0 : 0 ≤ X := by linarith
    have hnum : 0 < (D:ℝ)+X := by linarith
    have hbound : (D:ℝ)+X ≤ Y*g := by
      have hnn : 0 ≤ (D:ℝ)+Real.log A := by linarith
      dsimp only [Y]
      nlinarith only [hX,mul_nonneg hnn (sub_nonneg.mpr hg)]
    have hbase : a*b^2 ≤ d*g := by
      have hb : b = k*Real.sqrt (((D:ℝ)+X)/p₀) := rfl
      rw [hb,mul_pow,Real.sq_sqrt (div_nonneg hnum.le hp.le)]
      dsimp only [d]
      have hh := mul_le_mul_of_nonneg_left hbound
        (show 0 ≤ a*k^2/p₀ by positivity)
      simp only [div_eq_mul_inv] at hh ⊢
      linarith only [hh]
    have hroot := Real.rpow_le_rpow (mul_nonneg ha.le (sq_nonneg b)) hbase
      (show (0:ℝ) ≤ 1/3 by norm_num)
    rw [Real.mul_rpow hd (zero_le_one.trans hg)] at hroot
    have hmain := mul_le_mul_of_nonneg_right hroot
      (Real.rpow_nonneg (Nat.cast_nonneg T) (2/3:ℝ))
    have hqmin := Nat.ceil_lt_add_one (show 0 ≤ 32*p₀⁻¹*X by positivity)
    have hqmin' : (qmin:ℝ)+2 ≤ (32*p₀⁻¹*Y+3)*g := by
      have hXb : X ≤ Y*g := by linarith only [hbound,hD']
      have hh := mul_le_mul_of_nonneg_left hXb (by positivity : 0 ≤ 32*p₀⁻¹)
      change (qmin:ℝ) < 32*p₀⁻¹*X+1 at hqmin
      linarith only [hqmin,hh,hg]
    have hgT : g ≤ T := by linarith only [Real.log_le_sub_one_of_pos ht]
    have hG : g ≤ redrawGrowth T := by
      calc
        g = g^(2/3:ℝ)*g^(1/3:ℝ) := by
          rw [← Real.rpow_add_of_nonneg (zero_le_one.trans hg) (by norm_num) (by norm_num)]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (zero_le_one.trans hg) hgT (by norm_num))
          (Real.rpow_nonneg (zero_le_one.trans hg) _)
    have hconst' := mul_le_mul_of_nonneg_left (hg.trans hG) hconst
    have hceil := (mul_le_mul_of_nonneg_left hqmin' ha.le).trans
      (show a*((32*p₀⁻¹*Y+3)*g) ≤ a*((32*p₀⁻¹*Y+3)*redrawGrowth T) by
        gcongr)
    have hrate : rate T = 2*(a*b^2)^(1/3:ℝ)*(T:ℝ)^(2/3:ℝ)+a*(qmin+2)+const := by
      dsimp only [rate,redrawRate,a,b,qmin,X,const,C,Λ,E]
      ring
    rw [hrate]
    refine ⟨by positivity,?_,?_⟩
    · change _ ≤ (2*d^(1/3:ℝ)+a*(32*p₀⁻¹*Y+3)+const)*redrawGrowth T
      dsimp only [redrawGrowth,g] at hmain hconst' hceil ⊢
      linarith only [hmain,hconst',hceil]
    · have hb : 0 < b := by change 0 < k*Real.sqrt (((D:ℝ)+X)/p₀); positivity
      obtain ⟨_,_,hbalance⟩ := explorationOptimization a b T qmin ha hb hT
      have hterm : 0 ≤ b*T/Real.sqrt (q T) := by positivity
      change a*(↑(q T)+1)+b*T/Real.sqrt (q T) ≤ _ at hbalance
      linarith only [hbalance,hterm,hconst]
  have hbig : rate =O[atTop] redrawGrowth := by
    apply IsBigO.of_bound K
    filter_upwards [joint,eventually_ge_atTop 1] with T h ht
    have hn : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast ht)
    have hg : 0 ≤ redrawGrowth T := by dsimp [redrawGrowth]; positivity
    simpa [Real.norm_eq_abs,abs_of_nonneg h.1,abs_of_nonneg hg] using h.2.1
  refine ⟨?_,hbig⟩
  have hcost : (fun T : ℕ => ((n*(q T+1):ℕ):ℝ)) =O[atTop] rate := by
    apply IsBigO.of_bound ((n:ℝ)/a)
    filter_upwards [joint] with T h
    have hh := mul_le_mul_of_nonneg_left h.2.2 (div_nonneg hn'.le ha.le)
    have cancel : (n:ℝ)/a*a=n := by field_simp
    change ‖((n*(q T+1):ℕ):ℝ)‖ ≤ _*‖rate T‖
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg h.1,
      Nat.cast_mul,Nat.cast_add_one]
    linarith only [hh,congrArg (fun x : ℝ => x*((q T:ℝ)+1)) cancel]
  have small := ((hcost.trans hbig).trans_isLittleO redrawGrowth_sublinear).bound zero_lt_one
  filter_upwards [small] with T h
  change ‖((n*(q T+1):ℕ):ℝ)‖ ≤ 1*‖(T:ℝ)‖ at h
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _),one_mul] at h
  exact_mod_cast h

theorem persistentRedrawStatisticalTheorem : PersistentRedrawStatisticalTheorem :=
  ⟨uniformPersistentRedraw,redrawAsymptotics⟩

#print axioms persistentRedrawStatisticalTheorem
end
end RestlessMatchings.RedrawRegret
