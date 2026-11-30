import Statements.RedrawRegret
import Proofs.MainRegret
import Proofs.Capping
import Proofs.BPMCertificate

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning Estimation
noncomputable section

theorem predictive_hit_lower {S : Type} (P : S → Law S) (p : ℝ) (bad : S → Bool) (a : S)
    (ha : bad a = true) (hrow : ∀ x, p ≤ probability (P x) (· = a)) (μ : Law S)
    (n : ℕ) (hn : 0 < n) : p ≤ probability (predict P μ n) (fun x => bad x = true) := by
  classical
  cases n with
  | zero => omega
  | succ n =>
    have h (x) : p ≤ probability (P x) (fun y => bad y = true) := by
      refine (hrow x).trans ((P x).mono _ _ ?_)
      intro y
      by_cases hy : y = a
      · subst y; simp [indicator,ha]
      · simp [indicator,hy]; split <;> norm_num
    have hh := (predict P μ n).mono (fun _ => p) _ h
    rwa [Law.constant] at hh

theorem tested_hazard {E Y W : Type} {S : E → Type} (P : Kernel S) (p : ℝ)
    (left : Y → ℕ) (edge : Y → E) (prior : (y : Y) → Law (S (edge y))) (age : Y → ℕ)
    (bad : (e : E) → S e → Bool) (advance : (y : Y) → S (edge y) → Y)
    (progress : ∀ y x, 0 < left y →
      left (advance y x) + (if bad (edge y) x then 1 else 0) ≤ left y)
    (pay : Y → ℝ) (ready : (y : Y) → left y = 0 → W)
    (hrow : ∀ e x a, p ≤ probability (P e x) (· = a))
    (hbad : ∀ y, 0 < left y → ∃ x, bad (edge y) x = true)
    (hage : ∀ y, 0 < left y → 0 < age y) :
    HasHazard (testedClearing P left edge prior age bad advance progress pay ready) p := by
  intro y hy
  obtain ⟨a,ha⟩ := hbad y hy
  exact predictive_hit_lower (P (edge y)) p _ a ha (fun x => hrow _ x a) (prior y) _ (hage y hy)

private theorem expected_progress {Y W : Type} (clear : Clearing Y W) {p : ℝ}
    (hh : HasHazard clear p) (y : Y) (hy : 0 < clear.remaining y) :
    (clear.attempt y hy).mean (fun u => (clear.remaining u.next : ℝ)) ≤ clear.remaining y - p := by
  let μ := clear.attempt y hy
  let hit := fun u : Attempt clear.remaining y => u.success = true
  have hu (u : Attempt clear.remaining y) :
      (clear.remaining u.next : ℝ) + indicator hit u ≤ clear.remaining y := by
    have hi := u.progress
    cases hs : u.success <;> simp [indicator,hit,hs] at hi ⊢ <;> exact_mod_cast hi
  have h := μ.mono _ (fun _ => (clear.remaining y : ℝ)) hu
  rw [μ.add,μ.constant] at h
  have hp := hh y hy
  change p ≤ μ.mean (indicator hit) at hp
  change μ.mean (fun u => (clear.remaining u.next : ℝ)) ≤ _
  linarith

theorem expected_initialization {Y W : Type} (clear : Clearing Y W) {p : ℝ} (hp : 0 < p)
    (hh : HasHazard clear p) (L : ℕ) (y : Y) :
    initSlots clear L y ≤ clear.remaining y / p := by
  induction L generalizing y with
  | zero => exact div_nonneg (Nat.cast_nonneg _) hp.le
  | succ L ih =>
    by_cases h : clear.remaining y = 0
    · simp [initSlots,h]
    · rw [initSlots,dif_neg h]
      let μ := clear.attempt y (Nat.pos_of_ne_zero h)
      have hx := μ.mono _ (fun u => p⁻¹*(clear.remaining u.next : ℝ))
        (fun u => by simpa only [div_eq_inv_mul] using ih u.next)
      rw [μ.scale] at hx
      have hd := mul_le_mul_of_nonneg_left (expected_progress clear hh y (Nat.pos_of_ne_zero h))
        (inv_nonneg.mpr hp.le)
      change 1+μ.mean _ ≤ _
      calc
        _ ≤ 1+p⁻¹*((clear.remaining y : ℝ)-p) := add_le_add (le_refl 1) (hx.trans hd)
        _ = _ := by field_simp <;> ring

/-- Telescoping an initialized one-slot certificate while clearing can consume
an arbitrary random prefix of the finite horizon. -/
theorem clear_then_exploit {Y W : Type} (clear : Clearing Y W) (post : Model W Unit)
    (φ : W → ℝ) (g loss B H p : ℝ) (hp : 0 < p) (hh : HasHazard clear p)
    (hH : 0 ≤ H) (hg : g ≤ H) (hl : 0 ≤ loss) (hc : 0 ≤ B) (hs : SpanAtMost φ B)
    (hinit : ∀ y, 0 ≤ clear.reward y)
    (cert : ∀ w, g-loss + φ w ≤ score post φ w ()) (L : ℕ) (y : Y) :
    L*g-L*loss-B-(H/p)*clear.remaining y ≤ totalEarned clear post L y := by
  induction L generalizing y with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,sub_self,zero_sub,totalEarned]
    linarith [mul_nonneg (div_nonneg hH hp.le) (Nat.cast_nonneg (α := ℝ) (clear.remaining y))]
  | succ L ih =>
    by_cases hd : clear.remaining y = 0
    · rw [totalEarned,dif_pos hd]
      let w := clear.ready y hd
      have hblock := block_lower post (fun _ => ()) φ (g-loss) (φ w+B)
        (fun z => by linarith [hs z w]) cert (L+1) w
      simp only [hd,Nat.cast_zero,mul_zero,sub_zero]
      linarith only [hblock]
    · rw [totalEarned,dif_neg hd]
      let μ := clear.attempt y (Nat.pos_of_ne_zero hd)
      let const := (L:ℝ)*g-(L:ℝ)*loss-B
      have hlow := μ.mono (fun u => const + (-(H/p))*(clear.remaining u.next : ℝ))
        (fun u => totalEarned clear post L u.next)
        (fun u => by dsimp [const]; linarith only [ih u.next])
      rw [μ.add,μ.constant,μ.scale] at hlow
      have hd' := expected_progress clear hh y (Nat.pos_of_ne_zero hd)
      change μ.mean _ ≤ _ at hd'
      have hcost := mul_le_mul_of_nonneg_left hd' (div_nonneg hH hp.le)
      have hcancel : H/p*p = H := by field_simp
      change _ ≤ clear.reward y + μ.mean _
      push_cast
      dsimp [const] at hlow
      linarith only [hcost,hcancel,hl,hg,hlow,hinit y]

private theorem nonneg_earned {Y W : Type} (clear : Clearing Y W) (post : Model W Unit)
    (hc : ∀ y, 0 ≤ clear.reward y) (hp : ∀ w, 0 ≤ post.reward w ()) (L : ℕ) (y : Y) :
    0 ≤ totalEarned clear post L y := by
  have block (n : ℕ) (w : W) : 0 ≤ blockReward post (fun _ => ()) n w := by
    induction n generalizing w with
    | zero => rfl
    | succ n ih =>
      have hx := (post.next w ()).mono (fun _ => 0) _ ih
      rw [Law.constant] at hx
      exact add_nonneg (hp w) hx
  induction L generalizing y with
  | zero => rfl
  | succ L ih =>
    rw [totalEarned]
    split
    · exact block _ _
    · rename_i h
      have hx := (clear.attempt y (Nat.pos_of_ne_zero h)).mono (fun _ => 0) _ (fun u => ih u.next)
      rw [Law.constant] at hx
      exact add_nonneg (hc y) hx

theorem learnedBlockRegret : LearnedBlockRegret := by
  classical
  intro m n _ _ hmn S _ _ _ D T q c hD P prior r fit p₀ ρ δ ξ hp hρ hρ' hδ hδ' hξ
    hrow hdiam hr hproj htime
  dsimp only
  intro hq sp v hspan Y W clear start post φ hrem hh hinit hpost hφ hslot
  let Λ := (1-ρ)⁻¹
  let E := (Fintype.card (Edge m n) : ℝ)
  let B := E*Λ
  let C := E*(2+2/p₀)
  let β := 12*Real.sqrt (((D : ℝ) + Real.log (4*(Fintype.card (Edge m n) : ℝ)*D/δ))/(p₀*q))
  let U := Λ*β+ρ^c
  let loss := m*U*((1+Λ)/3+1/p₀)+4*ξ/3
  let d := design prior r
  let p := informationModel d P
  let law := explorationLaw hmn q P prior
  let good := fun ω => RowsWithin (rowProb (fit ω)) (rowProb P) β
  let τ := n*(q+1)
  let L := T-τ
  let z₀ : (e : Edge m n) → Label (S e) := fun _ => .unseen 0
  let earn := fun ω => explorationReward r q ω + totalEarned (clear ω) (post ω) L (start ω)
  let cost := (m*τ+B+m*E/p₀)/3 + C + T*loss
  have hΛ : 0 ≤ Λ := inv_nonneg.mpr (sub_nonneg.mpr hρ'.le)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hE : 0 ≤ E := Nat.cast_nonneg _
  have hB : 0 ≤ B := mul_nonneg hE hΛ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hU : 0 ≤ U := add_nonneg (mul_nonneg hΛ hβ) (pow_nonneg hρ _)
  have hLoss : 0 ≤ loss := by dsimp only [loss]; positivity
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  have hLt : (L:ℝ) ≤ T := Nat.cast_le.mpr (Nat.sub_le _ _)
  have htime' : (τ:ℝ)+L=T := by exact_mod_cast (Nat.add_sub_of_le htime)
  have hd (a : Assignment m n) : (d.selected a).length = m := by simp [d,design]
  have hrange (z) (a) : 0 ≤ p.reward z a ∧ p.reward z a ≤ m := by
    have hx := total_reward_bounds (fun e => predict (P e) (d.start z e) (d.age z e)) r hr (d.selected a)
    rw [hd] at hx
    exact hx
  have hg := gain_le p sp m B hspan (fun z a => (hrange z a).2) z₀
  have hv := Horizon.biasBridge (CCM.horizonModel p) v sp.gain B sp.bias sp.upper hspan T z₀
  have hmax : v.value T z₀ ≤ (T:ℝ)*m := by
    simpa using Horizon.biasBridge (CCM.horizonModel p) v m 0 (fun _ => 0)
      (fun z a => by simpa [Horizon.backup,CCM.horizonModel,Law.constant] using (hrange z a).2)
      (fun _ _ => by simp) T z₀
  have confidence : 1-δ ≤ probability law good :=
    uniform_transition_estimation (Edge m n) (Data S q) S D q hD P p₀ δ hp hrow hδ hδ'
      hq law (startLaw hmn q P prior) (fun e ω => ω e) (exploration_marginal hmn q P prior)
      (fun ω => rowProb (fit ω)) hproj
  have hfail := failure_of_confidence law good δ confidence
  have hpre (ω) : 0 ≤ explorationReward r q ω :=
    Finset.sum_nonneg (fun e _ => paid_nonneg (r e) (hr e) q (ω e).1 (ω e).2)
  have hN (ω) : ((clear ω).remaining (start ω) : ℝ) ≤ E := Nat.cast_le.mpr (hrem ω)
  constructor
  · intro ω
    exact (expected_initialization _ hp (hh ω) _ _).trans (div_le_div_of_nonneg_right (hN ω) hp.le)
  · let fail := fun ω => if good ω then (0:ℝ) else 1
    have compare (ω) : v.value T z₀/3 ≤ earn ω + (cost + ((m:ℝ)*T)*fail ω) := by
      by_cases hw : good ω
      · have hrows (e : Edge m n) (a : S e) : TVLe (P e a) (fit ω e a) β := by
          apply (tv_iff_subsets _ _ _).2
          intro F
          simpa only [rowProb,abs_sub_comm] using hw e a F
        have hpred (e : Edge m n) (μ : Law (S e)) (y : ℕ) :
            TVLe (predict (P e) μ y) (predict (fit ω e) μ (min y c)) U :=
          (Capping.predictionError _ _ μ ρ β hρ hρ' hβ (hdiam ω e) (hrows e) y c).2
        have cert (w) : sp.gain/3-loss+φ ω w ≤ score (post ω) (φ ω) w () := by
          have := hslot ω U hU hpred w
          change sp.gain/3-m*U*((1+Λ)/3+1/p₀)-4*ξ/3+φ ω w ≤ _ at this
          dsimp only [loss]
          linarith
        have he := clear_then_exploit (clear ω) (post ω) (φ ω) (sp.gain/3) loss C (m/3) p₀ hp
          (hh ω) (by positivity) (by linarith) hLoss hC (hφ ω) (hinit ω) cert L (start ω)
        have hscale := mul_le_mul_of_nonneg_right hLt hLoss
        have halpha := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) τ)
        have hrem' := mul_le_mul_of_nonneg_left (hN ω) (show 0 ≤ (m:ℝ)/3/p₀ by positivity)
        have ht := congrArg (fun x : ℝ => x*sp.gain) htime'
        simp only [fail,if_pos hw,mul_zero,add_zero]
        dsimp only [earn,cost]
        simp only [div_eq_mul_inv] at he hrem' ⊢
        linarith only [he,hv,hscale,halpha,hpre ω,hrem',ht]
      · have nn := add_nonneg (hpre ω) (nonneg_earned (clear ω) (post ω) (hinit ω) (hpost ω) L (start ω))
        simp only [fail,if_neg hw,mul_one]
        change 0 ≤ earn ω at nn
        have hMT : 0 ≤ (m:ℝ)*T := by positivity
        linarith only [nn,hcost,hmax,hMT]
    have hm := law.mono (fun _ => v.value T z₀/3) _ compare
    rw [law.constant,law.add earn,law.add (fun _ => cost),law.constant,law.scale] at hm
    change law.mean fail ≤ δ at hfail
    have hscaled := mul_le_mul_of_nonneg_left hfail (by positivity : 0 ≤ (m:ℝ)*T)
    change v.value T z₀/3-law.mean earn ≤ (m:ℝ)*T*((1+Λ)/3+1/p₀)*U+4*T*ξ/3+
      (m*n*(q+1)+B+m*E/p₀)/3+C+δ*m*T
    dsimp only [cost,loss,τ] at hm
    simp only [Nat.cast_mul,Nat.cast_add_one] at hm
    linarith only [hm,hscaled]

#print axioms expected_initialization
#print axioms learnedBlockRegret

theorem tunedRedrawBudget : TunedRedrawBudget := by
  intro M N E D p₀ ρ T c hM hN hE hD hp hρ hρ' hT hcap
  dsimp only
  let δ := (T:ℝ)⁻¹
  let X := Real.log (4*E*D/δ)
  let Λ := (1-ρ)⁻¹
  let C := (1+Λ)/3+1/p₀
  let a := M*N/3
  let b := 12*M*C*Λ*Real.sqrt ((D+X)/p₀)
  let qmin := ⌈32*p₀⁻¹*X⌉₊
  let q := explorationChoice a b T qmin
  let β := 12*Real.sqrt ((D+X)/(p₀*q))
  have hT' : 1 < (T:ℝ) := by exact_mod_cast hT
  have ht : 0 < (T:ℝ) := zero_lt_one.trans hT'
  have hδ : 0 < δ := inv_pos.mpr ht
  have hδ' : δ < 1 := (inv_lt_one₀ ht).mpr hT'
  have hΛ : 0 < Λ := inv_pos.mpr (sub_pos.mpr hρ')
  have hC : 0 < C := by dsimp only [C]; positivity
  have hX : 0 ≤ X := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hδ).mpr
    nlinarith [mul_le_mul_of_nonneg_right hE (zero_le_one.trans hD)]
  have hnum : 0 < D+X := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := mul_pos (by positivity) (Real.sqrt_pos_of_pos (div_pos hnum hp))
  obtain ⟨hmin,hqpos,hbal⟩ := explorationOptimization a b T qmin ha hb (Nat.cast_pos.mp ht)
  refine ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr hmin),hqpos,?_⟩
  have hcancel : (T:ℝ)*δ = 1 := by dsimp only [δ]; field_simp
  have hcut : (T:ℝ)*ρ^c ≤ 1 := (mul_le_mul_of_nonneg_left hcap ht.le).trans_eq hcancel
  have hcut' := mul_le_mul_of_nonneg_left hcut (mul_nonneg hM.le hC.le)
  have hsqrt : Real.sqrt ((D+X)/(p₀*q)) = Real.sqrt ((D+X)/p₀)/Real.sqrt q := by
    rw [← Real.sqrt_div (div_nonneg hnum.le hp.le), div_div]
  have hterm : M*T*C*Λ*β = b*T/Real.sqrt q := by
    dsimp only [β,b]
    rw [hsqrt]
    ring
  change M*T*C*(Λ*β+ρ^c)+4*T*δ/3+(M*N*(q+1)+E*Λ+M*E/p₀)/3+E*(2+2/p₀)+δ*M*T ≤
    2*(a*b^2)^(1/3 : ℝ)*(T : ℝ)^(2/3 : ℝ)+a*(qmin+2)+M*C+4/3+
    (E*Λ+M*E/p₀)/3+E*(2+2/p₀)+M
  have hfail := congrArg (fun x : ℝ => M*x) hcancel
  change a*(↑q+1)+b*T/Real.sqrt q ≤ _ at hbal
  dsimp only [a] at hbal ⊢
  linarith only [hbal,hterm,hcut',hcancel,hfail]

#print axioms tunedRedrawBudget
#print axioms tested_hazard
end
end RestlessMatchings.RedrawRegret
