import Statements.MainRegret
import Proofs.CCM
import Proofs.UniformEstimation

namespace RestlessMatchings.MainRegret
open Prediction Planning Estimation BiasPerturbation
noncomputable section

/-- The product observation law realizes each complete Markov block marginal. -/
theorem independent_marginal {E : Type} [DecidableEq E] {B : E → Type}
    (rows : (e : E) → Law (B e)) (base : (e : E) → B e) (L : List E)
    (i : E) (hi : i ∈ L) (f : B i → ℝ) :
    (independent rows base L).mean (fun z => f (z i)) = (rows i).mean f := by
  induction L with
  | nil => simp at hi
  | cons e es ih =>
    by_cases h : i = e
    · subst e
      simp [independent, Law.bind, Law.map, Law.point, Function.update_self, Law.constant]
    · change (independent rows base es).mean (fun z =>
        (rows e).mean (fun x => f (Function.update z e x i))) = _
      simp only [Function.update_of_ne h, Law.constant]
      exact ih ((List.mem_cons.mp hi).resolve_left h)

theorem coverIndex_spec {m n : ℕ} [NeZero n] (hmn : m ≤ n) (e : Edge m n) (c : Fin n) :
    Regret.channel hmn e.1 c = e.2 ↔ c = coverIndex hmn e := by
  have he : Regret.channel hmn e.1 (coverIndex hmn e) = e.2 := by
    simp [Regret.channel,coverIndex,add_comm]
  constructor
  · intro hc
    obtain ⟨k,_,hk⟩ := (Regret.cyclicPartition hmn).2 e.1 e.2
    exact (hk c hc).trans (hk _ he).symm
  · rintro rfl
    exact he

theorem gain_le {Z A : Type} (p : Model Z A) (sp : Solution p)
    (H B : ℝ) (hs : SpanAtMost sp.bias B) (hr : ∀ z a, p.reward z a ≤ H) (z₀ : Z) :
    sp.gain ≤ H := by
  let M := sSup (Set.range sp.bias)
  have hb : BddAbove (Set.range sp.bias) := by
    refine ⟨sp.bias z₀ + B, ?_⟩
    rintro _ ⟨z,rfl⟩
    linarith [hs z z₀]
  have hm (z : Z) : sp.bias z ≤ M := le_csSup hb ⟨z,rfl⟩
  have hu (z : Z) : sp.bias z ≤ H + M - sp.gain := by
    have hx := (p.next z (sp.select z)).mono _ (fun _ => M) hm
    rw [Law.constant] at hx
    have heq := sp.attain z
    dsimp only [score] at heq
    linarith [hr z (sp.select z)]
  have hx : M ≤ H+M-sp.gain := csSup_le ⟨sp.bias z₀,z₀,rfl⟩
    (by rintro _ ⟨z,rfl⟩; exact hu z)
  linarith

theorem total_reward_bounds {E : Type} {S : E → Type} (p : (e : E) → Law (S e))
    (r : (e : E) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (L : List E) :
    0 ≤ reward p r L ∧ reward p r L ≤ L.length := by
  induction L with
  | nil => simp [reward]
  | cons e es ih =>
    have he := mean_unit (p e) (hr e)
    change 0 ≤ (p e).mean (r e) + reward p r es ∧ _ ≤ _
    change 0 ≤ (p e).mean (r e) + reward p r es ∧
      (p e).mean (r e) + reward p r es ≤ ((e::es).length : ℝ)
    simp only [List.length_cons,Nat.cast_add_one]
    constructor <;> linarith

theorem paid_nonneg {S : Type} (r : S → ℝ) (hr : UnitTest r) (q : ℕ) (s : S)
    (ys : Steps S q) : 0 ≤ paid r s q ys := by
  induction q generalizing s with
  | zero => exact (hr s).1
  | succ q ih =>
    rcases ys with ⟨y,ys⟩
    exact add_nonneg (hr s).1 (ih y ys)

theorem exploration_marginal {m n : ℕ} [NeZero n] {S : Edge m n → Type}
    [∀ e, Nonempty (S e)] (hmn : m ≤ n) (q : ℕ) (P : Kernel S)
    (prior : (e : Edge m n) → Law (S e)) (e : Edge m n) (f : Block S q e → ℝ) :
    (explorationLaw hmn q P prior).mean (fun ω => f (ω e)) =
    (startLaw hmn q P prior e).mean (fun s => (paths (P e) s q).mean (fun ys => f (s,ys))) :=
  independent_marginal _ _ Finset.univ.toList e (by simp) f

theorem failure_of_confidence {Ω : Type} (law : Law Ω) (good : Ω → Prop) [DecidablePred good]
    (δ : ℝ) (h : 1-δ ≤ probability law good) :
    law.mean (fun ω => if good ω then (0:ℝ) else 1) ≤ δ := by
  have hfun : (fun ω => if good ω then (0:ℝ) else 1) =
      (fun ω => 1+(-1)*indicator good ω) := by
    funext ω; by_cases h : good ω <;> simp [indicator,h]
  rw [hfun,law.add,law.constant,law.scale]
  unfold probability at h
  linarith

theorem strongRegret : StrongRegret := by
  classical
  intro m n _ _ hmn S _ _ _ D T q hD P prior r fit p₀ ρ δ hp hρ hρ' hδ hδ' hrow
    hdiam hr hproj htime
  dsimp only
  intro hq sp sq v hposc hpspan hqosc hqspan
  let Λ := (1-ρ)⁻¹
  let B := (Fintype.card (Edge m n) : ℝ)*Λ
  let β := 12*Real.sqrt (((D : ℝ) + Real.log (4*(Fintype.card (Edge m n) : ℝ)*D/δ))/(p₀*q))
  let d := design prior r
  let p := informationModel d P
  let law := explorationLaw hmn q P prior
  let good := fun ω => RowsWithin (rowProb (fit ω)) (rowProb P) β
  have hΛ : 0 ≤ Λ := inv_nonneg.mpr (sub_nonneg.mpr hρ'.le)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hd (a : Assignment m n) : (d.selected a).length = m := by simp [d,design]
  have confidence : 1-δ ≤ probability law good :=
    uniform_transition_estimation (Edge m n) (Data S q) S D q hD P p₀ δ hp hrow hδ hδ'
      hq law (startLaw hmn q P prior) (fun e ω => ω e) (exploration_marginal hmn q P prior)
      (fun ω => rowProb (fit ω)) hproj
  have hfail := failure_of_confidence law good δ confidence
  have hrange (z) (a) : 0 ≤ p.reward z a ∧ p.reward z a ≤ m := by
    have hx := total_reward_bounds (fun e => predict (P e) (d.start z e) (d.age z e)) r hr (d.selected a)
    rw [hd] at hx
    exact hx
  have hpert (ω : Data S q) (hw : good ω) (u : ((e : Edge m n) → Label (S e)) → ℝ)
      (hu : LabelOscillation u Λ) : Within p (informationModel d (fit ω)) u (m*(Λ+Λ^2)*β) := by
    have hrows (e : Edge m n) (a : S e) : TVLe (P e a) (fit ω e a) β := by
      apply (tv_iff_subsets _ _ _).2
      intro F
      simpa only [rowProb,abs_sub_comm] using hw e a F
    intro z a
    exact (componentwise_bias_perturbation (Edge m n) S (fun e => Label (S e)) P (fit ω)
      ρ β (fun _ => β) hρ hρ' hβ (fun _ => hβ) (fun _ => le_rfl) (hdiam ω) hrows
      (d.start z) (d.age z) (d.ageBase z) d.record u r hu hr (d.selected a) m (hd a).le).2
  have holo := CCM.finiteRegret p sp v (fun _ => .unseen 0) law good
    (fun ω => informationModel d (fit ω)) sq (afterCover hmn q) (explorationReward r q)
    T n q m Λ β B δ htime (by positivity) hΛ hβ
    (mul_nonneg (Nat.cast_nonneg _) hΛ) hrange
    (gain_le p sp m B hpspan (fun z a => (hrange z a).2) (fun _ => .unseen 0)) hpspan
    (fun ω => Finset.sum_nonneg (fun e _ => paid_nonneg (r e) (hr e) q (ω e).1 (ω e).2))
    hqspan (fun ω hw => ⟨hpert ω hw sp.bias hposc,hpert ω hw (sq ω).bias (hqosc ω)⟩) hfail
  simpa only [Nat.cast_mul,Nat.cast_add_one] using holo

#print axioms strongRegret

theorem explorationOptimization : ExplorationOptimization := by
  intro a b T qmin ha hb hT
  let t : ℝ := T
  have ht : 0 < t := Nat.cast_pos.mpr hT
  let w : ℝ := (b*t/a)^(1/3 : ℝ)
  have hw : 0 < w := Real.rpow_pos_of_pos (div_pos (mul_pos hb ht) ha) _
  let q := explorationChoice a b T qmin
  have hqmin : qmin ≤ q := le_max_left _ _
  have hqceil : ⌈w^2⌉₊ ≤ q := le_max_right _ _
  have hwq : w^2 ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hqceil)
  have hqpos : 0 < q := by exact_mod_cast (lt_of_lt_of_le (sq_pos_of_pos hw) hwq)
  have hqu : (q : ℝ) ≤ qmin + w^2 + 1 := by
    have hceil := Nat.ceil_lt_add_one (sq_nonneg w)
    by_cases h : qmin ≤ ⌈w^2⌉₊
    · change ((max qmin ⌈w^2⌉₊ : ℕ) : ℝ) ≤ _
      rw [max_eq_right h]
      linarith [Nat.cast_nonneg (α := ℝ) qmin]
    · change ((max qmin ⌈w^2⌉₊ : ℕ) : ℝ) ≤ _
      rw [max_eq_left (le_of_not_ge h)]
      linarith [sq_nonneg w]
  have hcub (x : ℝ) (hx : 0 ≤ x) : (x^(1/3 : ℝ))^3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hcube : w^3 * a = b*t := by
    dsimp [w]
    rw [hcub _ (div_nonneg (mul_nonneg hb.le ht.le) ha.le)]
    field_simp
  have hterm : b*t / Real.sqrt q ≤ a*w^2 := by
    apply (div_le_iff₀ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hqpos))).mpr
    have hsq : w ≤ Real.sqrt q := by
      simpa [Real.sqrt_sq hw.le] using Real.sqrt_le_sqrt hwq
    have hm := mul_le_mul_of_nonneg_left hsq (mul_nonneg ha.le (sq_nonneg w))
    nlinarith only [hm,hcube]
  let rate := (a*b^2)^(1/3 : ℝ)*t^(2/3 : ℝ)
  have heq : a*w^2 = rate := by
    apply (pow_left_inj₀ (mul_nonneg ha.le (sq_nonneg _))
      (show 0 ≤ rate by dsimp [rate]; positivity) (by decide : 3 ≠ 0)).mp
    have ht3 : (t^(2/3 : ℝ))^3 = t^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      norm_num
    have hsq := congrArg (fun z : ℝ => z^2) hcube
    dsimp only [rate]
    rw [mul_pow ((a*b^2)^(1/3 : ℝ)) (t^(2/3 : ℝ)) 3,
      hcub _ (mul_nonneg ha.le (sq_nonneg b)), ht3]
    linear_combination a * hsq
  refine ⟨hqmin,hqpos,?_⟩
  have he := mul_le_mul_of_nonneg_left hqu ha.le
  change a*(↑q+1) + b*t/Real.sqrt q ≤ 2*(a*b^2)^(1/3 : ℝ)*t^(2/3 : ℝ)+a*(↑qmin+2)
  dsimp only [rate] at heq
  linarith

#print axioms explorationOptimization

theorem optimizedStrongRegret : OptimizedStrongRegret := by
  classical
  intro m n _ _ hmn S _ _ _ D T hD hT P prior r p₀ ρ hp hρ hρ' hr hrow
  dsimp only
  let Λ := (1-ρ)⁻¹
  let B := (Fintype.card (Edge m n) : ℝ)*Λ
  let δ := (T : ℝ)⁻¹
  let X := Real.log (4*(Fintype.card (Edge m n) : ℝ)*D/δ)
  let a := (m : ℝ)*n
  let b := 24*(m:ℝ)*(Λ+Λ^2)*Real.sqrt (((D:ℝ)+X)/p₀)
  let qmin := ⌈32*p₀⁻¹*X⌉₊
  let q := explorationChoice a b T qmin
  intro htime fit hdiam hproj sp sq v hposc hpspan hqosc hqspan
  have hT' : 1 < (T : ℝ) := by exact_mod_cast hT
  have ht : 0 < (T : ℝ) := zero_lt_one.trans hT'
  have hδ : 0 < δ := inv_pos.mpr ht
  have hδ' : δ < 1 := (inv_lt_one₀ ht).mpr hT'
  have hΛ : 0 < Λ := inv_pos.mpr (sub_pos.mpr hρ')
  let e : Edge m n := Classical.choice inferInstance
  have hD' : 1 ≤ (D : ℝ) := by
    exact_mod_cast (show 1 ≤ D from (Fintype.card_pos (α := S e)).trans_le (hD e))
  have hE : 1 ≤ (Fintype.card (Edge m n) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (Edge m n) from Fintype.card_pos)
  have hX : 0 ≤ X := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hδ).mpr
    nlinarith [mul_le_mul_of_nonneg_right hE (zero_le_one.trans hD')]
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have ha : 0 < a := mul_pos hmpos hnpos
  have hnum : 0 < (D : ℝ)+X := by linarith
  have hb : 0 < b := mul_pos (mul_pos (mul_pos (by norm_num) hmpos)
    (add_pos_of_pos_of_nonneg hΛ (sq_nonneg Λ))) (Real.sqrt_pos_of_pos (div_pos hnum hp))
  obtain ⟨hmin,hqpos,hbalanced⟩ := explorationOptimization a b T qmin ha hb (Nat.cast_pos.mp ht)
  have hqmin : 32*p₀⁻¹*X ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hmin)
  have hmain := strongRegret m n hmn S D T q hD P prior r fit p₀ ρ δ hp hρ hρ' hδ hδ'
    hrow hdiam hr hproj htime hqmin sp sq v hposc hpspan hqosc hqspan
  have hsqrt : Real.sqrt (((D : ℝ)+X)/(p₀*q)) = Real.sqrt (((D:ℝ)+X)/p₀)/Real.sqrt q := by
    rw [← Real.sqrt_div (div_nonneg hnum.le hp.le), div_div]
  have hfail : δ*m*T = m := by dsimp [δ]; field_simp
  have hterm : 2*(m : ℝ)*(Λ+Λ^2)*T*(12*Real.sqrt (((D:ℝ)+X)/(p₀*q))) = b*T/Real.sqrt q := by
    rw [hsqrt]
    dsimp only [b]
    ring
  simp only [Nat.cast_add_one] at hmain
  change _ ≤ (m:ℝ)*n*(q+1)+2*(m:ℝ)*(Λ+Λ^2)*T*(12*Real.sqrt (((D:ℝ)+X)/(p₀*q)))+
    2*B+δ*m*T at hmain
  rw [hterm,hfail] at hmain
  change _ ≤ 2*(a*b^2)^(1/3 : ℝ)*(T : ℝ)^(2/3 : ℝ)+a*(qmin+2)+2*B+m
  exact hmain.trans (add_le_add (add_le_add hbalanced (le_refl (2*B))) (le_refl (m:ℝ)))

#print axioms optimizedStrongRegret

theorem strongRegretBounds : StrongRegretBounds := ⟨strongRegret, optimizedStrongRegret⟩

#print axioms strongRegretBounds
end
end RestlessMatchings.MainRegret
