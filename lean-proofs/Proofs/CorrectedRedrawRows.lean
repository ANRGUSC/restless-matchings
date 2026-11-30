import Proofs.CorrectedRedrawRate

namespace RestlessMatchings.RedrawRegret
open Filter MainRegret Prediction Planning BPM Estimation RedrawFit
noncomputable section

theorem eventually_precise_rows (m n D : ℕ) (p ρ : ℝ) (hm : 0<m) (hn : 0<n)
    (hd : 0<D) (hp : 0<p) (hρ : 0≤ρ) (hr : ρ<1) : ∀ᶠ T : ℕ in atTop,
      12*Real.sqrt (((D:ℝ)+redrawLog m n D T)/(p*cubicCover n T)) < p := by
  let u := p^3/(16*((D:ℝ)+1))
  have hu : 0<u := by dsimp only [u]; positivity
  obtain ⟨_,_,ev⟩ := correctedBudget m n D u ρ hm hn hd hu hρ hr
  filter_upwards [ev,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1] with T h hl
  let X := redrawLog m n D T
  change 1 ≤ Real.log (T:ℝ) at hl
  let q := cubicCover n T
  have hT : (0:ℝ)<T := Nat.cast_pos.mpr (by have := h.1; omega)
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (cubicCover_spec n T hn).1.1
  have hA : 1≤4*(Fintype.card (Edge m n):ℝ)*D := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    have he : (1:ℝ) ≤ (m:ℝ)*n := by exact_mod_cast Nat.mul_pos hm hn
    have hd' : (1:ℝ)≤D := by exact_mod_cast hd
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right he (zero_le_one.trans hd')]
  have hX : 1≤X := by
    dsimp only [X,redrawLog]
    rw [div_inv_eq_mul,Real.log_mul (by linarith only [hA]) hT.ne']
    linarith [Real.log_nonneg hA]
  have hmin := h.2.2.1
  change 32*u⁻¹*X ≤ (q:ℝ) at hmin
  have upper : 32*X ≤ (q:ℝ)*u := by
    calc
      _ = (32*u⁻¹*X)*u := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hmin hu.le
  have cube := (le_div_iff₀ (show 0 < 16*((D:ℝ)+1) by positivity)).mp
    (show 32*X ≤ (q:ℝ)*p^3/(16*((D:ℝ)+1)) by simpa only [u,mul_div_assoc] using upper)
  have hDX : (D:ℝ)+X ≤ ((D:ℝ)+1)*X := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (sub_nonneg.mpr hX)]
  have hn0 : 0 ≤ ((D:ℝ)+X)/(p*q) := by positivity
  apply (sq_lt_sq₀ (by positivity) hp.le).mp
  rw [mul_pow,Real.sq_sqrt hn0,← mul_div_assoc]
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith [mul_pos (show 0<(D:ℝ)+1 by positivity) (zero_lt_one.trans_le hX)]

/-- If empirical subset probabilities are closer than the true entry floor,
an unvisited origin can only occur on a one-state edge. On this event both
choices of the default row are identical. -/
theorem uniform_rows_on_event {m n : ℕ} {S : Edge m n → Type}
    [∀ e,Fintype (S e)] [∀ e,Nonempty (S e)] [∀ e,DecidableEq (S e)]
    (P : Kernel S) (p β : ℝ) (hrow : ∀ e i j, p≤probability (P e i) (· = j))
    (hβ : β<p) (q : ℕ) (ω : Data S q) (good : RowsWithin (rawRows q ω) (rowProb P) β) (e) :
    uniformEmpirical (ω e).1 q (ω e).2 = empiricalMatrix (ω e).1 q (ω e).2 := by
  classical
  funext i j
  by_cases hz : (∑ k, count i k (ω e).1 q (ω e).2)=0
  · have same (k : S e) : k=i := by
      by_contra neq
      have h := good e i {k}
      change |empirical i (·∈({k}:Finset (S e))) (ω e).1 q (ω e).2 -
        probability (P e i) (·∈({k}:Finset (S e)))| ≤ β at h
      rw [empirical_subset] at h
      simp [empiricalMatrix,hz,Ne.symm neq] at h
      have hp' := hrow e i k
      linarith [le_abs_self (probability (P e i) (·=k))]
    have hc : Fintype.card (S e)=1 := Fintype.card_eq_one_iff.mpr ⟨i,same⟩
    simp [uniformEmpirical,empiricalMatrix,hz,hc,same j]
  · simp [uniformEmpirical,hz]

theorem boundedPostPay {m n : ℕ} [NeZero m] [NeZero n] {S : Edge m n → Type}
    [∀ e,Fintype (S e)] [∀ e,Nonempty (S e)] [∀ e,DecidableEq (S e)]
    (hmn : m≤n) (P : Kernel S) (r : (e : Edge m n) → S e → ℝ) (hr : ∀ e, UnitTest (r e))
    {ch : Channels (Edge m n) S} {p ξ : ℝ} (f : FittedSchedule ch p ξ) (L : ℕ) (y : InitState f.price) :
    let v := totalEarned (queueClearing hmn P r hr f) (f.selector.model (trueChannels P r hr)) L y
    0≤v ∧ v ≤ (L:ℝ)*Fintype.card (Edge m n) := by
  let E := (Fintype.card (Edge m n):ℝ)
  let ch' := trueChannels P r hr
  let clear := queueClearing hmn P r hr f
  let model := f.selector.model ch'
  have range (z : Labels S) (es : Finset (Edge m n)) :
      0 ≤ ∑ e ∈ es, (ch'.predictive z e).mean (r e) ∧ ∑ e ∈ es, (ch'.predictive z e).mean (r e) ≤ E := by
    refine ⟨Finset.sum_nonneg (fun e _ => (mean_unit _ (hr e)).1),?_⟩
    calc
      _ ≤ ∑ _e ∈ es, (1:ℝ) := Finset.sum_le_sum (fun e _ => (mean_unit _ (hr e)).2)
      _ ≤ _ := by simpa [E] using (Nat.cast_le.mpr (Finset.card_le_univ es) : (es.card:ℝ)≤E)
  have block (k : ℕ) (z : ReadyState f) :
      0≤blockReward model (fun _ => ()) k z ∧ blockReward model (fun _ => ()) k z ≤ (k:ℝ)*E := by
    induction k generalizing z with
    | zero => simp [blockReward]
    | succ k ih =>
      let μ := model.next z ()
      have h0 := μ.mono (fun _ => 0) _ (fun w => (ih w).1)
      have h1 := μ.mono _ (fun _ => (k:ℝ)*E) (fun w => (ih w).2)
      rw [Law.constant] at h0 h1
      have r0 := range z.val (f.selector.pad z)
      change 0≤model.reward z () + μ.mean _ ∧ model.reward z () + μ.mean _ ≤ _
      change 0≤model.reward z () ∧ model.reward z () ≤ E at r0
      exact ⟨add_nonneg r0.1 h0,by push_cast; linarith only [r0.2,h1]⟩
  change 0 ≤ totalEarned clear model L y ∧ totalEarned clear model L y ≤ (L:ℝ)*E
  induction L generalizing y with
  | zero => simp [totalEarned]
  | succ L ih =>
    simp only [totalEarned]
    split
    · exact block _ _
    · rename_i h
      let μ := clear.attempt y (Nat.pos_of_ne_zero h)
      have h0 := μ.mono (fun _ => 0) _ (fun u => (ih u.next).1)
      have h1 := μ.mono _ (fun _ => (L:ℝ)*E) (fun u => (ih u.next).2)
      rw [Law.constant] at h0 h1
      have r0 := range y.labels (assignmentEdges (coveringAssignment hmn (firstRemaining y)))
      change 0 ≤ clear.reward y ∧ clear.reward y ≤ E at r0
      exact ⟨add_nonneg r0.1 h0,by push_cast; linarith only [r0.2,h1]⟩

theorem compareRowPolicies {m n : ℕ} [NeZero m] [NeZero n] {S : Edge m n → Type}
    [∀ e,Fintype (S e)] [∀ e,Nonempty (S e)] [∀ e,DecidableEq (S e)]
    (hmn : m≤n) (P : Kernel S) (prior : (e : Edge m n) → Law (S e))
    (r : (e : Edge m n) → S e → ℝ) (hr : ∀ e, UnitTest (r e))
    (T q c : ℕ) {p₀ ρ : ℚ} (a b : Data S q → (e : Edge m n) → Fit (S e) ρ p₀)
    (make : (u : (e : Edge m n) → Fit (S e) ρ p₀) → FittedSchedule
      (fittedChannels (fun e => (u e).law) r hr c) p₀ (T:ℝ)⁻¹)
    (good : Data S q → Prop) [DecidablePred good] (δ : ℝ)
    (time : n*(q+1)≤T) (conf : 1-δ ≤ probability (explorationLaw hmn q P prior) good)
    (agree : ∀ ω, good ω → a ω=b ω) :
    correctedReward hmn P prior r hr T q c a (fun ω => make (a ω)) ≤
      correctedReward hmn P prior r hr T q c b (fun ω => make (b ω)) +
        (Fintype.card (Edge m n):ℝ)*T*δ := by
  let E := (Fintype.card (Edge m n):ℝ)
  let μ := explorationLaw hmn q P prior
  let L := T-n*(q+1)
  let pay := fun (ω : Data S q) (u : (e : Edge m n) → Fit (S e) ρ p₀) =>
    explorationReward r q ω + totalEarned (queueClearing hmn P r hr (make u))
      ((make u).selector.model (trueChannels P r hr)) L (initState hmn (make u).price q ω)
  let fail := fun ω => if good ω then (0:ℝ) else 1
  have h (ω : Data S q) : pay ω (a ω) ≤ pay ω (b ω) + (E*T)*fail ω := by
    by_cases hw : good ω
    · simp [fail,hw,agree ω hw]
    · have h1 := (boundedPostPay hmn P r hr (make (a ω)) L (initState hmn (make (a ω)).price q ω)).2
      have h0 := (boundedPostPay hmn P r hr (make (b ω)) L (initState hmn (make (b ω)).price q ω)).1
      have he : 0≤E := Nat.cast_nonneg _
      have hL : (L:ℝ)≤T := Nat.cast_le.mpr (Nat.sub_le _ _)
      simp only [pay,fail,if_neg hw,mul_one]
      change _ ≤ (L:ℝ)*E at h1
      linarith only [h1,h0,mul_le_mul_of_nonneg_right hL he]
  have mean := μ.mono _ _ h
  rw [μ.add (fun x => pay x (b x)) (fun x => (E*T)*fail x),μ.scale (E*T) fail] at mean
  have tail := failure_of_confidence μ good δ conf
  simp only [correctedReward,if_pos time]
  have hcoef : 0 ≤ E*(T:ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact mean.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left tail hcoef))

#print axioms uniform_rows_on_event
#print axioms compareRowPolicies
end
end RestlessMatchings.RedrawRegret
