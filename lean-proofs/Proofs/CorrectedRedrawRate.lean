import Proofs.CorrectedRedrawCover

namespace RestlessMatchings.RedrawRegret
open Filter Asymptotics MainRegret
noncomputable section

/-- Eventual uniform cost envelope for the paper's exact integer block.
All unknown transition matrices, reward functions and fitted policies
have been eliminated from this numerical bound. -/
theorem correctedBudget (m n D : ℕ) (p₀ ρ : ℝ) (hm : 0<m) (hn : 0<n) (hD : 0<D)
    (hp : 0<p₀) (_hρ : 0≤ρ) (hr : ρ<1) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ T : ℕ in atTop,
      1<T ∧ n*(cubicCover n T+1)≤T ∧ 32*p₀⁻¹*redrawLog m n D T ≤ cubicCover n T ∧
      ∀ c : ℕ, ρ^c ≤ (T:ℝ)⁻¹ →
        let q := cubicCover n T
        let E := (Fintype.card (Edge m n):ℝ)
        let Λ := (1-ρ)⁻¹
        let β := 12*Real.sqrt (((D:ℝ)+redrawLog m n D T)/(p₀*q))
        m*T*((1+Λ)/3+1/p₀)*(Λ*β+ρ^c) + 4*T*(T:ℝ)⁻¹/3 +
          (m*n*(q+1)+E*Λ+m*E/p₀)/3+E*(2+2/p₀)+(T:ℝ)⁻¹*m*T ≤ K*correctedGrowth T := by
  obtain ⟨k,hk,estimate⟩ := cubicCover_estimates n hn
  let E := (Fintype.card (Edge m n):ℝ)
  let A := 4*E*D
  let Y := (D:ℝ)+Real.log A+1
  let C := redrawC p₀ ρ
  let Λ := (1-ρ)⁻¹
  let J := (n:ℝ)*Y/p₀
  let K := 12*m*C*Λ*Real.sqrt J + m*C+4/3+((m:ℝ)*n*(k+1)+E*Λ+m*E/p₀)/3+E*(2+2/p₀)+m
  have hm' : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hD' : (1:ℝ)≤D := by exact_mod_cast hD
  have he : 1≤E := by
    dsimp only [E]; rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast Nat.mul_pos hm hn
  have hA : 1≤A := by dsimp [A]; nlinarith [mul_le_mul_of_nonneg_right he (zero_le_one.trans hD')]
  have hla := Real.log_nonneg hA
  have hY : 0<Y := by dsimp [Y]; linarith
  have hΛ : 0<Λ := inv_pos.mpr (sub_pos.mpr hr)
  have hC : 0<C := by change 0<(1+Λ)/3+1/p₀; positivity
  have hJ : 0<J := by dsimp only [J]; positivity
  have hE := zero_le_one.trans he
  have hK : 0<K := by dsimp only [K]; positivity
  let B := 32*p₀⁻¹*Y*(n:ℝ)
  have hB : 0<B := by dsimp only [B]; positivity
  have hsmall := ((isLittleO_log_rpow_atTop (show (0:ℝ)<2/3 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (inv_pos.mpr hB)
  have hfeas := redrawGrowth_sublinear.bound (show 0<((n:ℝ)*(k+1))⁻¹ by positivity)
  refine ⟨K,hK,?_⟩
  filter_upwards [estimate,hsmall,hfeas,eventually_ge_atTop 2] with T est small feasible ht
  let q := cubicCover n T
  let g := redrawGrowth T
  let l := Real.log T
  let X := redrawLog m n D T
  obtain ⟨hg,hl,hlow,hupp⟩ := est
  change 1≤g at hg
  change 1≤l at hl
  change g≤(n:ℝ)*q at hlow
  change (q:ℝ)≤k*g at hupp
  have ht' : (0:ℝ)<T := Nat.cast_pos.mpr (by omega)
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (cubicCover_spec n T hn).1.1
  have hX : X=Real.log A+l := by
    change Real.log (A/(T:ℝ)⁻¹)=_; rw [div_inv_eq_mul,Real.log_mul (by linarith only [hA] : A≠0) ht'.ne']
  have hx : 0≤X := by linarith
  have hy : (D:ℝ)+X ≤ Y*l := by
    dsimp only [Y]
    nlinarith [mul_nonneg (show 0≤(D:ℝ)+Real.log A by linarith) (sub_nonneg.mpr hl)]
  have hgl : g^3 = (T:ℝ)^2*l := redrawGrowth_cube T (zero_le_one.trans hl)
  have gbound : (T:ℝ)^(2/3:ℝ) ≤ g := le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow hl (by norm_num))
  have hcompare : g ≤ correctedGrowth T := by
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans hl)
        (Real.log_le_log ht' (by linarith only [ht'] : (T:ℝ)≤2*T)) (by norm_num))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  change ‖Real.log (T:ℝ)‖ ≤ B⁻¹*‖(T:ℝ)^(2/3:ℝ)‖ at small
  rw [Real.norm_of_nonneg (zero_le_one.trans hl),Real.norm_of_nonneg (by positivity)] at small
  have sqsmall : B*l ≤ (T:ℝ)^(2/3:ℝ) := (le_inv_mul_iff₀ hB).mp small
  change ‖g‖ ≤ ((n:ℝ)*(k+1))⁻¹*‖(T:ℝ)‖ at feasible
  rw [Real.norm_of_nonneg (zero_le_one.trans hg),Real.norm_of_nonneg ht'.le] at feasible
  have ff := (le_inv_mul_iff₀ (show 0<(n:ℝ)*(k+1) by positivity)).mp feasible
  have hqplus : (q:ℝ)+1 ≤ (k+1)*g := by linarith only [hupp,hg]
  have time : n*(q+1) ≤ T := by
    have ht'' := (mul_le_mul_of_nonneg_left hqplus hn'.le)
    rw [← mul_assoc] at ht''
    exact_mod_cast ht''.trans ff
  have hmin : 32*p₀⁻¹*X ≤ q := by
    have hh := mul_le_mul_of_nonneg_left (show X ≤ Y*l by linarith only [hy,hD'])
      (by positivity : 0≤32*p₀⁻¹)
    apply (mul_le_mul_iff_right₀ hn').mp
    calc
      _ ≤ (n:ℝ)*(32*p₀⁻¹*(Y*l)) := mul_le_mul_of_nonneg_left hh hn'.le
      _ = B*l := by dsimp [B]; ring
      _ ≤ _ := sqsmall.trans (gbound.trans hlow)
  refine ⟨by omega,time,hmin,?_⟩
  intro c hc
  dsimp only
  let s := Real.sqrt (((D:ℝ)+X)/(p₀*q))
  have hs : 0≤s := Real.sqrt_nonneg _
  have hs2 : s^2 = ((D:ℝ)+X)/(p₀*q) := Real.sq_sqrt (by positivity)
  have hj2 := Real.sq_sqrt hJ.le
  have hcoeff : (T:ℝ)^2*((D:ℝ)+X) ≤ J*g^2*(p₀*q) := by
    calc
      _ ≤ (T:ℝ)^2*(Y*l) := mul_le_mul_of_nonneg_left hy (sq_nonneg _)
      _ = Y*g^3 := by rw [hgl]; ring
      _ ≤ Y*g^2*((n:ℝ)*q) := by
        calc
          _ = Y*g^2*g := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = _ := by dsimp only [J]; field_simp
  have hstat : (T:ℝ)*s ≤ Real.sqrt J*g := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,hs2,hj2,← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr hcoeff
  have htinv : (T:ℝ)*(T:ℝ)⁻¹=1 := mul_inv_cancel₀ ht'.ne'
  have htail := (mul_le_mul_of_nonneg_left hc ht'.le).trans (le_of_eq htinv)
  have hparts := mul_le_mul_of_nonneg_left hstat (show 0≤12*(m:ℝ)*C*Λ by positivity)
  have hparts' := mul_le_mul_of_nonneg_left htail (show 0≤(m:ℝ)*C by positivity)
  have hcover := mul_le_mul_of_nonneg_left hqplus (show 0≤(m:ℝ)*n by positivity)
  let W := (m:ℝ)*C+4/3+(E*Λ+m*E/p₀)/3+E*(2+2/p₀)+m
  have hw : 0≤W := by dsimp only [W]; positivity
  have hconst := le_mul_of_one_le_right hw hg
  have hlast : (T:ℝ)⁻¹*m*T=m := by calc
    _ = ((T:ℝ)*(T:ℝ)⁻¹)*m := by ring
    _ = _ := by rw [htinv,one_mul]
  change (m:ℝ)*T*C*(Λ*(12*s)+ρ^c)+4*T*(T:ℝ)⁻¹/3+
    (m*n*((q:ℝ)+1)+E*Λ+m*E/p₀)/3+E*(2+2/p₀)+(T:ℝ)⁻¹*m*T ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left hcompare hK.le)
  dsimp only [K,W] at hconst ⊢
  linarith only [hparts,hparts',hcover,hconst,hlast,htinv]

#print axioms correctedBudget
end
end RestlessMatchings.RedrawRegret
