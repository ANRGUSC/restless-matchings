import Statements.Planning
import Proofs.BiasPerturbation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.CompleteField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

namespace RestlessMatchings.Planning

open scoped BigOperators
open RestlessMatchings.Prediction
open RestlessMatchings.BiasPerturbation

variable {Z A : Type}

private theorem expect_mono (p : Law Z) {f g : Z → ℝ} (h : ∀ x, f x ≤ g x) :
    p.mean f ≤ p.mean g :=
  p.mono f g h

private theorem expect_const (p : Law Z) (b : ℝ) :
    p.mean (fun _ => b) = b :=
  p.constant b

private theorem expect_shift (p : Law Z) (b : ℝ) (f : Z → ℝ) :
    p.mean (fun y => b + f y) = b + p.mean f := by
  rw [p.add (fun _ => b) f, p.constant]

private theorem expect_sub (p : Law Z) (f g : Z → ℝ) :
    p.mean (fun y => f y - g y) = p.mean f - p.mean g := by
  calc
    _ = p.mean (fun y => f y + (-1) * g y) := by simp [sub_eq_add_neg]
    _ = p.mean f + (-1) * p.mean g := by rw [p.add f (fun y => (-1) * g y), p.scale]
    _ = _ := by simp [sub_eq_add_neg]

private theorem score_close {p q : Model Z A} {h : Z → ℝ} {c : ℝ}
    (hc : Within p q h c) (z : Z) (a : A) :
    score p h z a ≤ score q h z a + c ∧ score q h z a ≤ score p h z a + c := by
  have h₁ := le_abs_self (p.reward z a - q.reward z a)
  have h₂ := neg_le_abs (p.reward z a - q.reward z a)
  have h₃ := le_abs_self ((p.next z a).mean h - (q.next z a).mean h)
  have h₄ := neg_le_abs ((p.next z a).mean h - (q.next z a).mean h)
  have h₅ := hc z a
  unfold score
  constructor <;> linarith

/-- Iterating a uniformly positive drift would violate the upper bound on the bias.
This argument works even when the bias does not attain its supremum. -/
private theorem no_positive_drift (next : Z → Law Z) (h : Z → ℝ) (g b : ℝ)
    (z₀ : Z) (hb : ∀ z, h z ≤ b) (hd : ∀ z, g + h z ≤ (next z).mean h) : g ≤ 0 := by
  have bound (n : ℕ) : ∀ z, h z ≤ b - (n : ℝ) * g := by
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      intro z
      have he := expect_mono (next z) ih
      rw [expect_const] at he
      push_cast
      linarith [hd z]
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - h z₀) / g)
  have hn' := (div_lt_iff₀ hpos).mp hn
  linarith [bound n z₀]

/-- Comparison of optimal gains by running the true-model selector under the fitted model. -/
theorem gain_comparison (p q : Model Z A) (sp : Solution p) (sq : Solution q)
    (c B : ℝ) (hp : SpanAtMost sp.bias B) (hq : SpanAtMost sq.bias B)
    (hc : Within p q sp.bias c) (z₀ : Z) : sp.gain ≤ sq.gain + c := by
  let π := sp.select
  apply sub_nonpos.mp
  apply no_positive_drift (fun z => q.next z (π z)) (fun z => sp.bias z - sq.bias z)
    _ (sp.bias z₀ - sq.bias z₀ + 2 * B) z₀
  · intro z
    linarith [hp z z₀, hq z₀ z]
  · intro z
    rw [expect_sub]
    have ht := sp.attain z
    have hq' := sq.upper z (sp.select z)
    have hc' := (score_close hc z (sp.select z)).1
    dsimp [π, score] at *
    linarith

/-- Telescoping an expected one-slot lower bound yields a finite-block guarantee. -/
theorem block_lower (p : Model Z A) (π : Z → A) (h : Z → ℝ) (g b : ℝ)
    (hb : ∀ z, h z ≤ b) (hd : ∀ z, g + h z ≤ score p h z (π z)) (L : ℕ) :
    ∀ z, (L : ℝ) * g + h z - b ≤ blockReward p π L z := by
  induction L with
  | zero =>
    intro z
    simp only [Nat.cast_zero, zero_mul, zero_add, blockReward]
    linarith [hb z]
  | succ n ih =>
    intro z
    have he := expect_mono (p.next z (π z))
      (f := fun y => ((n : ℝ) * g - b) + h y) (g := blockReward p π n)
      (fun y => by linarith [ih y])
    rw [expect_shift] at he
    have step := hd z
    unfold score at step
    simp only [Nat.cast_succ, add_mul, one_mul, blockReward, score]
    linarith

/-- Paper Lemma “Plug-in policy transfer”. Its premises use the bounded ACOE
solutions supplied by the observation-indexed bias-span lemma. -/
theorem transfer : TransferStatement := by
  intro Z A p q sp sq c B hp hq hcP hcQ L z
  have hgain := gain_comparison p q sp sq c B hp hq hcP z
  have hscaled := mul_le_mul_of_nonneg_left hgain (show 0 ≤ (L : ℝ) by positivity)
  have hblock := block_lower p sq.select sq.bias (sq.gain - c) (sq.bias z + B)
    (fun y => by linarith [hq y z]) (fun y => by
      have heq := sq.attain y
      have hc := (score_close hcQ y (sq.select y)).2
      linarith) L z
  linarith

/-- A stationary planner may be suboptimal and have its own Poisson bias. -/
theorem approximate_block : ApproximateBlockStatement := by
  intro Z A p q sp sq π gπ u B ε H Λ b δ hp hq hu hπgain hπeq hcP hcπ L z
  let cOpt := H * Λ * (1 + Λ) * δ
  let cπ := H * Λ * (1 + b) * δ
  have hgain : sp.gain ≤ sq.gain + cOpt := gain_comparison p q sp sq cOpt B hp hq hcP z
  have htotal : sp.gain ≤ gπ + ε + cOpt := by linarith
  have hscaled := mul_le_mul_of_nonneg_left htotal (show 0 ≤ (L : ℝ) by positivity)
  have hblock := block_lower p π u (gπ - cπ) (u z + B)
    (fun y => by linarith [hu y z]) (fun y => by
      have hc : score q u y (π y) ≤ score p u y (π y) + cπ :=
        (score_close hcπ y (π y)).2
      linarith [hπeq y]) L z
  dsimp [cOpt, cπ] at hscaled hblock
  linarith

/-- Approximate planning decomposition (extended edition, Proposition
`prop:planning`), with the two perturbation bounds derived from edge kernels. -/
theorem approximate_planning : ApproximatePlanningStatement := by
  intro E A _ S T _ _ design P Q H ρ δ hρ hρ' hδ hrow herr hr hlen
  dsimp only
  intro sp sq π gπ u B ε b hsp hoscP hsq hu hb hosc hgain heq
  let Λ := (1 - ρ)⁻¹
  have hΛ : 0 ≤ Λ := inv_nonneg.mpr (sub_nonneg.mpr hρ'.le)
  have error_bound (v : ((e : E) → T e) → ℝ) (c : ℝ) (hc : 0 ≤ c)
      (hv : LabelOscillation v c) :
      Within (informationModel design P) (informationModel design Q) v (H * Λ * (1 + c) * δ) := by
    intro z a
    let p := fun e => predict (P e) (design.start z e) (design.age z e)
    let q := fun e => predict (Q e) (design.start z e) (design.age z e)
    have he (e : E) : TVLe (p e) (q e) (Λ * δ) :=
      prediction_power _ _ _ hρ hρ' hδ (contracts_of_row_diameter _ _ hρ (hrow e)) (herr e) _
    have hs := matching_score_difference p q (Λ * δ) (mul_nonneg hΛ hδ) he
      (design.ageBase z) design.record v c hc hv design.reward hr (design.selected a) H (hlen a)
    exact hs.trans (le_of_eq (by ring))
  exact approximate_block _ _ sp sq π gπ u B ε H Λ b δ hsp hsq hu hgain heq
    (error_bound sp.bias Λ hΛ hoscP) (error_bound u b hb hosc)

/-- A global bias-span bound also bounds a change in one edge label. -/
theorem absolute_of_span (u : Z → ℝ) (B : ℝ) (hu : SpanAtMost u B) (z z' : Z) :
    |u z - u z'| ≤ B := by
  apply abs_le.mpr
  constructor <;> linarith [hu z z', hu z' z]

/-- Specialization of the coefficient when the policy bias has the optimal coordinate bound. -/
theorem exact_coefficient (H Λ b δ : ℝ) (hH : 0 ≤ H) (hΛ : 0 ≤ Λ) (hδ : 0 ≤ δ)
    (hb : b ≤ Λ) :
    H * Λ * (2 + Λ + b) * δ ≤ 2 * H * (Λ + Λ ^ 2) * δ := by
  have h := mul_le_mul_of_nonneg_right hb (mul_nonneg (mul_nonneg hH hΛ) hδ)
  linarith

theorem negative_threshold : NegativeThresholdStatement := by
  intro f w c r d t hf hw hd ht hfeas htight
  by_contra h
  have ht' : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have hstep := mul_lt_mul_of_pos_right ht' hw
  have hchange := mul_le_mul_of_nonpos_right (hf ht) hd.le
  linarith

/-- Every state carries positive play mass, hence has a tight dual
constraint, once finite LP duality supplies the paired optima. -/
theorem tight_state : TightStateStatement := by
  intro S D _ _ x slack K r c hx hK hs hflow hconnect hobj hslack
  classical
  have seed : ∃ k t, 0 < x k t := by
    by_contra! h
    have hz (k : S) (t : D) : x k t = 0 := le_antisymm (h k t) (hx k t)
    simp [hz] at hobj
  obtain ⟨k₀, t₀, ht₀⟩ := seed
  have spread {i j : S} (arc : ∀ t, 0 < K i t j) (hi : ∃ t, 0 < x i t) :
      ∃ t, 0 < x j t := by
    obtain ⟨t, ht⟩ := hi
    have inner : x i t * K i t j ≤ ∑ d, x i d * K i d j :=
      Finset.single_le_sum (fun d _ => mul_nonneg (hx i d) (hK i d j)) (Finset.mem_univ t)
    have outer : (∑ d, x i d * K i d j) ≤ ∑ l, ∑ d, x l d * K l d j :=
      Finset.single_le_sum (fun l _ => Finset.sum_nonneg
        (fun d _ => mul_nonneg (hx l d) (hK l d j))) (Finset.mem_univ i)
    have hj := (mul_pos ht (arc t)).trans_le (inner.trans outer)
    rw [← hflow j] at hj
    obtain ⟨d, _, hd⟩ := (Finset.sum_pos_iff_of_nonneg (fun d _ => hx j d)).mp hj
    exact ⟨d, hd⟩
  have support (k : S) : ∃ t, 0 < x k t := by
    have path := hconnect k₀ k
    induction path with
    | refl => exact ⟨t₀, ht₀⟩
    | tail _ arc ih => exact spread arc ih
  intro k
  obtain ⟨t, ht⟩ := support k
  have rowzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun d _ => mul_nonneg (hx i d) (hs i d)))).mp hslack
  have entryzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun d _ => mul_nonneg (hx k d) (hs k d))).mp (rowzero k (Finset.mem_univ k)) t
      (Finset.mem_univ t)
  exact ⟨t, ht, (mul_eq_zero.mp entryzero).resolve_left ht.ne'⟩

theorem local_thresholds_from_optima : LocalThresholdsFromOptima := by
  intro S D _ _ age first r v drift f K x c w h1 hage hf hx hK hconn hflow
    htime hpred hdual hobj hw
  classical
  let slack := fun k t => c + (age t : ℝ) * w - (r k + f k (age t) * drift k)
  let ev := fun k t => ∑ j, K k t j * v j
  have hstationary : (∑ k, ∑ t, x k t * ev k t) = ∑ k, ∑ t, x k t * v k := by
    calc
      _ = ∑ k, ∑ t, ∑ j, (x k t * K k t j) * v j := by
        simp only [ev, Finset.mul_sum, mul_assoc]
      _ = ∑ k, ∑ j, ∑ t, (x k t * K k t j) * v j := by
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ t, (x k t * K k t j) * v j := Finset.sum_comm
      _ = ∑ j, (∑ t, x j t) * v j := by simp only [hflow, Finset.sum_mul]
      _ = _ := by simp only [Finset.sum_mul]
  have hs (k : S) (t : D) : 0 ≤ slack k t := sub_nonneg.mpr (hdual k t)
  have hzero : (∑ k, ∑ t, x k t * slack k t) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun t _ => mul_nonneg (hx k t) (hs k t))
    calc
      _ = ∑ k, ∑ t, (((age t : ℝ) * x k t) * w - (r k - c) * x k t -
          x k t * ev k t + x k t * v k) := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro t _
        dsimp only [slack, ev]
        rw [← hpred k t]
        ring
      _ = (∑ k, ∑ t, (age t : ℝ) * x k t) * w -
          (∑ k, ∑ t, (r k - c) * x k t) - (∑ k, ∑ t, x k t * ev k t) +
          ∑ k, ∑ t, x k t * v k := by
        simp only [Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ ≤ 0 := by
        rw [hstationary, hobj]
        linarith [mul_le_mul_of_nonneg_right htime hw.le]
  have hall := tight_state x slack K r c hx hK hs hflow hconn (hobj.symm ▸ hw) hzero
  intro k
  obtain ⟨t₀, _, ht₀⟩ := hall k
  let tight := fun t => c + (age t : ℝ) * w = r k + f k (age t) * drift k
  have hex : ∃ n : ℕ, ∃ t : D, age t = n ∧ tight t :=
    ⟨age t₀, t₀, rfl, sub_eq_zero.mp ht₀⟩
  obtain ⟨t, ht, he⟩ := Nat.find_spec hex
  refine ⟨t, he, ?_, ?_⟩
  · intro d hd
    rw [ht]
    exact Nat.find_min' hex ⟨d, rfl, hd⟩
  · intro hd
    apply negative_threshold (f k) w c (r k) (drift k) (age t) (hf k) hw hd (hage t) _ he
    simpa [h1] using hdual k first

theorem residual_factor : ResidualFactorStatement := by
  intro ε η hε hη
  have hd : 0 < 4 + ε := by linarith
  have hr := (le_div_iff₀ hd).mp hη
  have hη' : η < 1 := lt_of_le_of_lt hη ((div_lt_one hd).2 (by linarith))
  apply (div_le_iff₀ (by linarith : 0 < 1 - η)).2
  linarith

theorem approximation_from_residual : ApproximationFromResidual := by
  intro B ξ η ε gOpt gBPM hB hε hη hres hopt hpolicy
  have hη' : η < 1 := lt_of_le_of_lt hη
    ((div_lt_one (show 0 < 4 + ε by linarith)).2 (by linarith))
  have hrat := (div_le_iff₀ (sub_pos.mpr hη')).mp (residual_factor ε η hε hη)
  have hlow : (1 - η) * B ≤ gBPM := by linarith
  calc
    gOpt ≤ (3 + η) * B := by linarith
    _ ≤ ((3 + ε) * (1 - η)) * B := mul_le_mul_of_nonneg_right hrat hB
    _ = (3 + ε) * ((1 - η) * B) := mul_assoc _ _ _
    _ ≤ (3 + ε) * gBPM := mul_le_mul_of_nonneg_left hlow (by linarith)

theorem endpoint_accounting : EndpointAccountingStatement := by
  intro U V E _ _ _ _ _ left right w
  have side {X : Type} [Fintype X] [DecidableEq X] (endpoint : E → X) :
      (∑ x : X, ∑ e : E, if endpoint e = x then w e else 0) = ∑ e : E, w e := by
    rw [Finset.sum_comm]
    simp
  rw [side left, side right, two_mul]

private theorem distinct_insert {E X : Type} [DecidableEq E] [DecidableEq X]
    (f : E → X) (M : Finset E) (e : E) (hm : DistinctEndpoints f M)
    (hf : f e ∉ M.image f) : DistinctEndpoints f (insert e M) := by
  intro x hx y hy hxy
  by_cases hxe : x = e
  · subst x
    by_cases hye : y = e
    · exact hye.symm
    · have hym := (Finset.mem_insert.mp hy).resolve_left hye
      exact False.elim (hf (hxy.symm ▸ Finset.mem_image_of_mem f hym))
  · have hxm := (Finset.mem_insert.mp hx).resolve_left hxe
    by_cases hye : y = e
    · subst y
      exact False.elim (hf (hxy ▸ Finset.mem_image_of_mem f hxm))
    · exact hm x hxm y ((Finset.mem_insert.mp hy).resolve_left hye) hxy

theorem covered_price : CoveredPriceStatement := by
  intro U V E _ _ _ _ left right w eligible M hw hmax
  have covered (e : E) (he : e ∈ eligible) :
      left e ∈ M.image left ∨ right e ∈ M.image right := by
    by_contra! hn
    have hnot : e ∉ M := fun hem => hn.1 (Finset.mem_image_of_mem left hem)
    exact hmax.2.2 e he hnot
      ⟨distinct_insert left M e hmax.2.1.1 hn.1,
       distinct_insert right M e hmax.2.1.2 hn.2⟩
  have side {X : Type} [DecidableEq X] (f : E → X) :
      (∑ x ∈ M.image f, ∑ e : E, if f e = x then w e else 0) =
        ∑ e : E, if f e ∈ M.image f then w e else 0 := by
    rw [Finset.sum_comm]
    simp
  rw [side left, side right, ← Finset.sum_add_distrib]
  let credit := fun e : E =>
    (if left e ∈ M.image left then w e else 0) +
    (if right e ∈ M.image right then w e else 0)
  calc
    ∑ e ∈ eligible, w e ≤ ∑ e ∈ eligible, credit e := by
      apply Finset.sum_le_sum
      intro e he
      have h := covered e he
      dsimp only [credit]
      split_ifs <;> first | linarith [hw e] | tauto
    _ ≤ ∑ e : E, credit e := by
      apply Finset.sum_le_univ_sum_of_nonneg
      intro e
      dsimp only [credit]
      split_ifs <;> linarith [hw e]

theorem selected_credit : SelectedCreditStatement := by
  intro f c w r d t y hf _ ht hselected
  rcases hselected with ⟨_, rfl, rfl⟩ | ⟨hd, hy⟩
  · simpa using ht.le
  · rw [min_eq_right hy]
    have h := mul_le_mul_of_nonneg_right (hf hy) hd
    linarith

theorem slot_drift : SlotDriftStatement := by
  intro U V E _ _ _ _ left right w credit eligible M hw hm hsel hready hidle
  classical
  let price := fun e => vertexPrice left w (left e) + vertexPrice right w (right e)
  have hcover : (∑ e ∈ eligible, w e) ≤ ∑ e ∈ M, price e := by
    have h := covered_price left right w eligible M hw hm
    change _ ≤ (∑ u ∈ M.image left, vertexPrice left w u) +
      (∑ v ∈ M.image right, vertexPrice right w v) at h
    simpa only [Finset.sum_image hm.2.1.1, Finset.sum_image hm.2.1.2,
      ← Finset.sum_add_distrib, price] using h
  have indicator (s : Finset E) (g : E → ℝ) :
      (∑ e : E, if e ∈ s then g e else 0) = ∑ e ∈ s, g e := by
    rw [← Finset.sum_filter]
    simp
  let idle := fun e => if e ∈ eligible then 0 else w e
  calc
    (∑ e, w e) = (∑ e ∈ eligible, w e) + ∑ e, idle e := by
      rw [← indicator eligible w, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : e ∈ eligible <;> simp [idle, h]
    _ ≤ (∑ e ∈ M, price e) + ∑ e, idle e := add_le_add hcover le_rfl
    _ ≤ ∑ e, credit e := by
      rw [← indicator M price, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro e _
      by_cases hp : e ∈ M
      · have he := hsel e hp
        simp only [if_pos hp, idle, if_pos (hm.1 hp), add_zero, price]
        linarith [hw e]
      · by_cases hn : e ∈ eligible
        · simpa only [if_neg hp, idle, if_pos hn, add_zero] using hready e hn hp
        · simpa only [if_neg hp, idle, if_neg hn, zero_add] using hidle e hn

#print axioms transfer
#print axioms approximate_planning
#print axioms local_thresholds_from_optima
#print axioms selected_credit
#print axioms slot_drift
#print axioms approximation_from_residual

end RestlessMatchings.Planning
