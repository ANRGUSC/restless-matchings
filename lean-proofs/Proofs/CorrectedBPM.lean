import Statements.BPMOrderReward
import Proofs.InitializedBPM

namespace RestlessMatchings.Planning.BPM
open Prediction Filter
open scoped BigOperators
noncomputable section

private theorem average_ceiling (f : ℕ → ℝ) (g C : ℝ)
    (lo : ∀ᶠ n : ℕ in atTop, (0:ℝ) ≤ f n / n)
    (bound : ∀ n : ℕ, f n ≤ n*g+C) :
    limsup (fun n : ℕ => f n / n) atTop ≤ g := by
  have eventuallyUpper (y : ℝ) (hy : g < y) : ∀ᶠ n : ℕ in atTop, f n / n < y := by
    obtain ⟨N,hN⟩ := exists_nat_gt (C/(y-g))
    filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
    have h := (div_lt_iff₀ (sub_pos.mpr hy)).mp
      (hN.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
    have np : (0:ℝ)<n := Nat.cast_pos.mpr ((le_max_left _ _).trans hn)
    exact (div_lt_iff₀ np).mpr (by nlinarith [bound n])
  exact (limsup_le_iff (isBoundedUnder_of_eventually_ge lo).isCoboundedUnder_le
    (isBoundedUnder_of_eventually_le
      ((eventuallyUpper (g+1) (by linarith)).mono (fun _ h => h.le)))).mpr eventuallyUpper

private theorem average_floor (f : ℕ → ℝ) (g C cap : ℝ)
    (up : ∀ n : ℕ, f n ≤ n*cap) (bound : ∀ n : ℕ, n*g-C ≤ f n) :
    g ≤ liminf (fun n : ℕ => f n / n) atTop := by
  have eventuallyLower (y : ℝ) (hy : y < g) : ∀ᶠ n : ℕ in atTop, y < f n / n := by
    obtain ⟨N,hN⟩ := exists_nat_gt (C/(g-y))
    filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
    have h := (div_lt_iff₀ (sub_pos.mpr hy)).mp
      (hN.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
    have np : (0:ℝ)<n := Nat.cast_pos.mpr ((le_max_left _ _).trans hn)
    exact (lt_div_iff₀ np).mpr (by nlinarith [bound n])
  have hcap : ∀ᶠ n : ℕ in atTop, f n / n ≤ cap := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by simpa only [mul_comm cap] using up n)
  exact (le_liminf_iff (isBoundedUnder_of_eventually_le hcap).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge
      ((eventuallyLower (g-1) (by linarith)).mono (fun _ h => h.le)))).mpr eventuallyLower

variable {U V E A : Type} [Fintype E] [DecidableEq E] {S D : E → Type}
  {left : E → U} {right : E → V} {p : Prices S}

private def designatedGreedy (p : Prices S) (left : E → U) (right : E → V)
    [DecidableEq U] [DecidableEq V] : Schedule p left right := by
  let pick := fun z : {z : Labels S // p.Valid left right z} =>
    greedy left right (p.eligible z.val).toList (p.good z.val)
  have hpick (z : {z : Labels S // p.Valid left right z}) :
      p.good z.val ⊆ pick z ∧ MaximalMatching left right (p.eligible z.val) (pick z) := by
    apply greedy_completion _ _ _ _ z.property.1
    intro e he
    obtain ⟨hw, hd⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, Or.inl hd⟩
  exact ⟨pick,pick,fun z => (hpick z).2, fun z => (hpick z).1,
    fun _ => Finset.Subset.rfl,fun z => (hpick z).2.2.1⟩

private theorem completion_mono {X : Type} (core : Model (List E × Labels S) Unit)
    (actual : Model X Unit) (project : X → List E × Labels S)
    (a : AdmissibleCompletion core actual project) (n : ℕ) : ∀ x,
    blockReward core (fun _ => ()) n (project x) ≤ blockReward actual (fun _ => ()) n x := by
  induction n with
  | zero => intro; exact le_rfl
  | succ n ih =>
    intro x
    simp only [blockReward,score]
    rw [← a.next x]
    exact add_le_add (a.reward x) ((actual.next x ()).mono _ _ ih)

private theorem edgeRewardBound (ch : Channels E S) (z : Labels S) (M : Finset E) :
    (∑ e ∈ M, (ch.predictive z e).mean (ch.reward e)) ≤ Fintype.card E := by
  calc
    _ ≤ ∑ _ ∈ M, (1:ℝ) := Finset.sum_le_sum fun e _ => (mean_bounds ch z e).2
    _ ≤ Fintype.card E := by simpa using (show (M.card:ℝ) ≤ Fintype.card E by
      exact_mod_cast Finset.card_le_univ M)

private theorem identity_admissible (ch : Channels E S) (s : Schedule p left right) :
    AdmissibleCompletion (designatedModel ch s) (designatedModel ch s) id := by
  classical
  refine ⟨fun _ _ => rfl,fun _ => le_rfl,?_⟩
  rintro ⟨es,z⟩
  cases es with
  | nil =>
    simp only [designatedModel]
    split
    · exact edgeRewardBound ch z _
    · exact Nat.cast_nonneg _
  | cons e es =>
    exact ((mean_bounds ch z e).2).trans (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩)

private theorem designated_phase (ch : Channels E S) (s : Schedule p left right)
    (partialPick : ∀ z, s.pad z = s.choose z) (n : ℕ) :
    ∀ z (hz : p.Valid left right z), blockReward (designatedModel ch s) (fun _ => ()) n ([],z) =
      blockReward (s.model ch) (fun _ => ()) n ⟨z,hz⟩ := by
  classical
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro z hz
    simp only [blockReward,score,designatedModel,dif_pos hz]
    have obs := fun w : {z : Labels S // p.Valid left right z} => ih w.val w.property
    change _ + ((s.model ch).next ⟨z,hz⟩ ()).mean _ = _ + _
    rw [show (s.model ch).reward ⟨z,hz⟩ () =
      ∑ e ∈ s.choose ⟨z,hz⟩, (ch.predictive z e).mean (ch.reward e) by
        simp only [Schedule.model,partialPick]]
    exact congrArg₂ (· + ·) rfl (congrArg _ (funext obs))

private theorem queue_lower (ch : Channels E S) (s : Schedule p left right)
    (partialPick : ∀ z, s.pad z = s.choose z) (n : ℕ) :
    ∀ es z, QueueInvariant p es z →
    queueEarned ch p (fun _ _ => 0) (runAfter s ch) n es z ≤
      blockReward (designatedModel ch s) (fun _ => ()) n (es,z) := by
  induction n with
  | zero => intros; exact le_rfl
  | succ n ih =>
    intro es z inv
    cases es with
    | nil =>
      have hz := cleared_valid p left right inv
      rw [designated_phase ch s partialPick _ z hz]
      simp [queueEarned,runAfter,hz]
    | cons e es =>
      have h := (ch.predictive z e).mono _ _ (fun x => ih _ _ (clearing_invariant p e es z x inv))
      change 0 + _ ≤ (ch.predictive z e).mean (ch.reward e) + _
      exact add_le_add (mean_bounds ch z e).1 h

private theorem oracle_ceiling [Nonempty A] (ch : Channels E S) (acts : A → Finset E)
    (price lo : ℝ) (ψ : Labels S → ℝ) (floor : ∀ z, lo ≤ ψ z)
    (dual : ∀ z a, score (ch.model acts) ψ z a ≤ price+ψ z) (z : Labels S) :
    limsup (fun n : ℕ => horizonOracle (ch.model acts) n z / n) atTop ≤ price := by
  let q := ch.model acts
  let π : HistoryPolicy (Labels S) A := fun _ _ => Law.point (Classical.choice ‹Nonempty A›)
  have nonneg (n : ℕ) : ∀ hist y, 0 ≤ historyReward q π n hist y := by
    induction n with
    | zero => intros; exact le_rfl
    | succ n ih =>
      intro hist y
      let a := Classical.choice ‹Nonempty A›
      have h := (q.next y a).mono (fun _ => 0) _ (ih ((y,a)::hist))
      rw [Law.constant] at h
      exact add_nonneg (Finset.sum_nonneg fun e _ => (mean_bounds ch y e).1) h
  have bound (n : ℕ) (pol : HistoryPolicy (Labels S) A) := dual_history_bound q pol price lo ψ floor dual n [] z
  apply average_ceiling _ price (ψ z-lo)
  · apply Eventually.of_forall
    intro n
    have hb : BddAbove (Set.range fun pol : HistoryPolicy (Labels S) A => historyReward q pol n [] z) :=
      ⟨(n:ℝ)*price+ψ z-lo,by rintro _ ⟨pol,rfl⟩; exact bound n pol⟩
    exact div_nonneg ((nonneg n [] z).trans (le_csSup hb ⟨π,rfl⟩)) (Nat.cast_nonneg _)
  · intro n
    change sSup (Set.range fun pol : HistoryPolicy (Labels S) A => historyReward q pol n [] z) ≤ _
    apply csSup_le (show (Set.range fun pol : HistoryPolicy (Labels S) A =>
      historyReward q pol n [] z).Nonempty from ⟨_,π,rfl⟩)
    rintro _ ⟨pol,rfl⟩
    linarith only [bound n pol]

/-- The factor proof applies to the very local rules supplied by a
planner, including its chosen optimal potentials and tight endpoints. -/
theorem supplied_schedule_reward_for [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    [Nonempty A] [∀ e, Fintype (S e)] [∀ e, DecidableEq (S e)] [∀ e, Nonempty (S e)]
    [∀ e, Fintype (D e)] (K : (e : E) → ThresholdData (S e) (D e)) (ch : Channels E S)
    (left : E → U) (right : E → V) (acts : A → Finset E)
    (H : Represents K ch) (hacts : ∀ a, Matching left right (acts a))
    (pL : U → ℝ) (pR : V → ℝ) (hL : ∀ u, 0 ≤ pL u) (hR : ∀ v, 0 ≤ pR v)
    (p : Prices S) (R : LocalRules ch p left right pL pR)
    (hpos : ∀ e i, 0 < p.factor e i 1) (s : Schedule p left right)
    (partialPick : ∀ z, s.pad z = s.choose z) (queue : List E) (covers : ∀ e,0<p.w e → e∈queue) :
    AdmissibleCompletion (designatedModel ch s) (designatedModel ch s) id ∧
      ∀ ε η : ℝ, 0 ≤ ε → η ≤ ε/(4+ε) → residualNorm left right p.w pL pR ≤ η * ∑ e, p.w e →
        RewardFromQueue ch acts p s (3+ε) queue := by
  classical
  refine ⟨identity_admissible _ _,?_⟩
  have eqBad : isBad p = fun e i => decide (0 ≤ (K e).drift (p.v e) i) := by
    funext e i
    apply decide_eq_decide.mpr
    have eq := (R.model_drift e i 1 le_rfl).symm.trans (represented_drift H e i 1 le_rfl (p.v e))
    exact ⟨fun hh => nonneg_of_mul_nonneg_right (eq ▸ mul_nonneg (hpos e i).le hh) ((K e).factor_pos i),
      fun hh => nonneg_of_mul_nonneg_right (eq.symm ▸ mul_nonneg ((K e).factor_pos i).le hh) (hpos e i)⟩
  obtain ⟨C,hC,hcost⟩ := queue_clearing K ch p.v H
  rw [← eqBad] at hcost
  obtain ⟨D₀,hD₀,post⟩ := post_bounds R s
  let B := ∑ e, p.w e
  let ξ := residualNorm left right p.w pL pR
  let g := B-ξ
  let u := (∑ i, pL i)+(∑ j, pR j)+B
  have hB : 0 ≤ B := Finset.sum_nonneg fun e _ => R.w_nonneg e
  have budget : u ≤ 3*B+ξ := by
    have mass {J : Type} [Fintype J] (v a : J → ℝ) :
        (∑ j, v j) ≤ (∑ j, a j)+∑ j, |v j-a j| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by linarith [le_abs_self (v j-a j)]
    have total := endpoint_accounting left right p.w
    change (∑ i, vertexPrice left p.w i)+(∑ j, vertexPrice right p.w j) = 2*B at total
    dsimp only [u,ξ,residualNorm]
    linarith only [total,mass pL (vertexPrice left p.w),mass pR (vertexPrice right p.w)]
  have dual := matching_dual ch acts left right p.w pL pR p.v R.w_nonneg hL hR R.v_nonneg hacts
    (fun e k d hd => by linarith [R.feasible e k d hd,R.model_drift e k d hd])
  intro ε η hε hη hres z X actual prj adm x hstart
  have heta : η ≤ 1 := hη.trans ((div_le_one (by linarith)).mpr (by linarith))
  have hg : 0 ≤ g := sub_nonneg.mpr (hres.trans ((mul_le_mul_of_nonneg_right heta hB).trans_eq (one_mul B)))
  let L := (queue.map C).sum
  let z₀ := (prj x).2
  have inv : QueueInvariant p queue z₀ := fun e he hn => (hn (covers e he)).elim
  have floor (n : ℕ) : n*g-(D₀+g*L) ≤ blockReward actual (fun _ => ()) n x := by
    have hh := cleared_reward ch p left right (fun _ _ => 0) (runAfter s ch) g D₀ hD₀
      (fun _ _ => le_rfl) post n queue z₀ inv
    have cc := mul_le_mul_of_nonneg_left (hcost n queue z₀) hg
    have low := queue_lower ch s partialPick n _ z₀ inv
    have lift := completion_mono _ actual prj adm n x
    rw [show prj x = (queue,z₀) from Prod.ext hstart rfl] at lift
    have combined := hh.trans (low.trans lift)
    change _ ≤ g*L at cc
    linarith only [combined,cc]
  have bound (n : ℕ) : blockReward actual (fun _ => ()) n x ≤ n*(Fintype.card E:ℝ) := by
    have hh := history_ceiling actual (fun _ _ => Law.point ()) _ (fun y _ => adm.bounded y) n [] x
    simpa only [stationary_reward] using hh
  have hactual := average_floor _ _ _ _ bound floor
  have hUpper := oracle_ceiling ch acts u _ _ dual.1 dual.2 z
  exact (div_le_iff₀ (show 0 < 3+ε by linarith)).mpr (by
    have ratio := approximation_from_residual B ξ η ε _ g hB hε hη hres (hUpper.trans budget) le_rfl
    exact ratio.trans (by simpa only [mul_comm (3+ε)] using
      mul_le_mul_of_nonneg_left hactual (show 0 ≤ 3+ε by linarith)))

theorem supplied_schedule_reward [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    [Nonempty A] [∀ e, Fintype (S e)] [∀ e, DecidableEq (S e)] [∀ e, Nonempty (S e)]
    [∀ e, Fintype (D e)] (K : (e : E) → ThresholdData (S e) (D e)) (ch : Channels E S)
    (left : E → U) (right : E → V) (acts : A → Finset E)
    (H : Represents K ch) (hacts : ∀ a, Matching left right (acts a))
    (pL : U → ℝ) (pR : V → ℝ) (hL : ∀ u, 0 ≤ pL u) (hR : ∀ v, 0 ≤ pR v)
    (p : Prices S) (R : LocalRules ch p left right pL pR)
    (hpos : ∀ e i, 0 < p.factor e i 1) (s : Schedule p left right)
    (partialPick : ∀ z, s.pad z = s.choose z) :
    AdmissibleCompletion (designatedModel ch s) (designatedModel ch s) id ∧
      ∀ ε η : ℝ, 0 ≤ ε → η ≤ ε/(4+ε) → residualNorm left right p.w pL pR ≤ η * ∑ e, p.w e →
        RewardFactor ch acts p s (3+ε) :=
  supplied_schedule_reward_for K ch left right acts H hacts pL pR hL hR p R hpos s partialPick (retainedQueue p)
    (fun e he => by simpa [retainedQueue] using he)

private theorem supplied_prices [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    [Nonempty A] [∀ e, Fintype (S e)] [∀ e, DecidableEq (S e)] [∀ e, Nonempty (S e)]
    [∀ e, Fintype (D e)] (K : (e : E) → ThresholdData (S e) (D e)) (ch : Channels E S)
    (left : E → U) (right : E → V) (acts : A → Finset E)
    (H : Represents K ch) (hacts : ∀ a, Matching left right (acts a))
    (pL : U → ℝ) (pR : V → ℝ) (hL : ∀ u, 0 ≤ pL u) (hR : ∀ v, 0 ≤ pR v) :
    ∃ (p : Prices S) (s : Schedule p left right),
      (∀ e, (K e).Minimizes (pL (left e)+pR (right e)) (p.w e)) ∧
      (∀ z, s.choose z = greedy left right (p.eligible z.val).toList (p.good z.val)) ∧
      AdmissibleCompletion (designatedModel ch s) (designatedModel ch s) id ∧
      ∀ ε η : ℝ, 0 ≤ ε → η ≤ ε/(4+ε) → residualNorm left right p.w pL pR ≤ η * ∑ e, p.w e →
        RewardFactor ch acts p s (3+ε) := by
  obtain ⟨p,R,hopt,_,hpos⟩ := local_rules_data K ch left right pL pR H hL hR
  let s := designatedGreedy p left right
  obtain ⟨adm,factor⟩ := supplied_schedule_reward K ch left right acts H hacts
    pL pR hL hR p R hpos s (fun _ => rfl)
  exact ⟨p,s,fun e => (hopt e).1,fun _ => rfl,adm,factor⟩

theorem correctedBPMReward : CorrectedBPMReward := by
  intro U V E A _ _ _ _ _ _ _ S D _ _ _ _ K ch left right acts H hm
  dsimp only
  constructor
  · obtain ⟨pL,pR,q,hL,hR,_,hq,hres⟩ := balanced_planner K ch left right H
    obtain ⟨p,s,hmn,greedy,idAdm,factor⟩ := supplied_prices K ch left right acts H hm pL pR hL hR
    have heq : p.w = q.w := funext fun e => (hmn e).unique (hq e).1
    have hz : residualNorm left right p.w pL pR = 0 := by simpa only [heq] using hres
    exact ⟨pL,pR,p,s,hL,hR,⟨hmn,greedy,idAdm⟩,hz,by
      simpa only [add_zero] using factor 0 0 le_rfl (by norm_num) (by simp [hz])⟩
  · intro pL pR hL hR
    obtain ⟨p,s,hmn,greedy,idAdm,factor⟩ := supplied_prices K ch left right acts H hm pL pR hL hR
    exact ⟨p,s,⟨hmn,greedy,idAdm⟩,fun ε η he => factor ε η he.le⟩

#print axioms correctedBPMReward

end
end RestlessMatchings.Planning.BPM
