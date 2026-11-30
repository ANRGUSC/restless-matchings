import Statements.InitializedBPM
import Proofs.ClearedReward
import Proofs.GreedyFactor

namespace RestlessMatchings.Planning.BPM
open RestlessMatchings.Prediction
open scoped BigOperators

variable {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
  [DecidableEq U] [DecidableEq V] [DecidableEq E] {S : E → Type} [∀ e, Fintype (S e)]

private theorem post_step {ch : Channels E S} {p : Prices S} {l : E → U} {r : E → V}
    {pL : U → ℝ} {pR : V → ℝ} (R : LocalRules ch p l r pL pR) (s : Schedule p l r) (y) :
    let B := ∑ e, p.w e
    let ξ := residualNorm l r p.w pL pR
    let φ := fun w : {z : Labels S // p.Valid l r z} => globalPotential (p.lowerLocal ch) w.val
    ((∑ u, pL u)+(∑ v, pR v)+B ≤ 3*B+ξ) ∧ B-ξ+φ y ≤ score (s.model ch) φ y () := by
  let M := s.choose y
  have budgets := residual_budgets l r p.w (credit ch p y.val M) pL pR (p.eligible y.val) M
    R.w_nonneg (s.maximal y) (fun e he => play_credit R s y e he)
  have eligible (e : E) (he : e ∈ p.eligible y.val) (hn : e ∉ M) :
      0 ≤ credit ch p y.val M e := by
    rw [idle_credit s y e hn]
    split <;> first | exact R.w_nonneg e | exact le_rfl
  have ineligible (e : E) (he : e ∉ p.eligible y.val) : p.w e ≤ credit ch p y.val M e := by
    have hn : e ∉ M := fun hm => he ((s.maximal y).1 hm)
    rw [idle_credit s y e hn]
    by_cases hw : 0 < p.w e
    · have ht : age y.val e < p.threshold e (y.val e).1 := by
        by_contra! ht
        exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw, Or.inr ht⟩)
      rw [if_pos ⟨hw,ht⟩]
    · rw [if_neg (fun h => hw h.1)]
      exact le_of_not_gt hw
  obtain ⟨up,low⟩ := budgets eligible ineligible
  refine ⟨up,?_⟩
  let φ := p.lowerLocal ch
  have each := additive_score ch (fun a : Finset E => a) φ y.val M
  have hraw : (∑ e, credit ch p y.val M e) + globalPotential φ y.val =
      score (ch.model (fun a : Finset E => a)) (globalPotential φ) y.val M := by
    rw [each]
    unfold globalPotential
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => sub_add_cancel _ _)
  have padded : score (ch.model (fun a : Finset E => a)) (globalPotential φ) y.val M ≤
      score (s.model ch) (fun w => globalPotential φ w.val) y () :=
    add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (s.pad_contains y)
      (fun e _ _ => (mean_bounds ch y.val e).1)) le_rfl
  exact (add_le_add low le_rfl).trans (hraw.le.trans padded)

private theorem post_bounds {ch : Channels E S} {p : Prices S} {l : E → U} {r : E → V}
    {pL : U → ℝ} {pR : V → ℝ} (R : LocalRules ch p l r pL pR) (s : Schedule p l r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n z, p.Valid l r z →
      n*((∑ e, p.w e)-residualNorm l r p.w pL pR)-D ≤ runAfter s ch n z := by
  let bound := fun e => ∑ i, (p.v e i+p.w e*(p.threshold e i : ℝ))
  have nn (e : E) (k : S e) : 0 ≤ p.v e k + p.w e * (p.threshold e k : ℝ) :=
    add_nonneg (R.v_nonneg _ _) (mul_nonneg (R.w_nonneg _) (Nat.cast_nonneg _))
  have localBound (e : E) (x : S e × ℕ) : -1 ≤ p.lowerLocal ch e x ∧ p.lowerLocal ch e x ≤ bound e := by
    by_cases hw : 0 < p.w e
    · have up := Finset.single_le_sum (fun i _ => nn e i) (Finset.mem_univ x.1)
      have minU := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (min_le_right (x.2+1) (p.threshold e x.1)) :
          ((min (x.2+1) (p.threshold e x.1) : ℕ):ℝ) ≤ p.threshold e x.1) hw.le
      have mn : (1:ℝ) ≤ (min (x.2+1) (p.threshold e x.1) : ℕ) := by
        exact_mod_cast (le_min (Nat.succ_pos _) (R.threshold_pos e x.1))
      simp only [Prices.lowerLocal,if_pos hw,bound]
      constructor <;> linarith [(ch.bounded e x.1).1,(ch.bounded e x.1).2,
        mul_nonneg hw.le (sub_nonneg.mpr mn),R.v_nonneg e x.1]
    · simp only [Prices.lowerLocal,if_neg hw]
      exact ⟨by norm_num,Finset.sum_nonneg fun k _ => nn e k⟩
  let C := (∑ e, bound e)+(Fintype.card E:ℝ)
  have nnC : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ => nn e i)
    (Nat.cast_nonneg _)
  refine ⟨C,nnC,?_⟩
  intro n z hz
  let φ := fun y : {z : Labels S // p.Valid l r z} => globalPotential (p.lowerLocal ch) y.val
  have hb := block_lower (s.model ch) (fun _ => ()) φ _ (∑ e, bound e)
    (fun w => Finset.sum_le_sum fun e _ => (localBound e (w.val e)).2)
    (fun y => (post_step R s y).2) n ⟨z,hz⟩
  have lo : -(Fintype.card E:ℝ) ≤ φ ⟨z,hz⟩ := by
    simpa only [φ,globalPotential,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg,mul_one]
      using Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun e _ => (localBound e (z e)).1)
  simp only [runAfter,dif_pos hz]
  dsimp only [C]
  linarith only [hb,lo]

theorem initialized_bpm : InitializedBPMStatement := by
  classical
  intro U V A _ _ _ _ S D _ _ _ _ K ch acts pL pR hcard H hacts hL hR
  obtain ⟨p,R,hopt,_,hfactor⟩ := local_rules_data K ch Prod.fst Prod.snd pL pR H hL hR
  let s := greedySchedule p hcard
  refine ⟨p,s,fun y => ⟨rfl,rfl,(complete_padding hcard (s.choose y) (s.maximal y).2.1).2.2⟩,
    fun e => (hopt e).1,?_⟩
  have eqBad : isBad p = fun e x => decide (0 ≤ (K e).drift (p.v e) x) := by
    funext e x
    change decide (0 ≤ p.drift e x) = decide (0 ≤ (K e).drift (p.v e) x)
    apply decide_eq_decide.mpr
    have h := (R.model_drift e x 1 le_rfl).symm.trans (represented_drift H e x 1 le_rfl (p.v e))
    constructor
    · intro hh
      have hpos := mul_nonneg (hfactor e x).le hh
      rw [h] at hpos
      exact nonneg_of_mul_nonneg_right hpos ((K e).factor_pos x)
    · intro hh
      have hpos := mul_nonneg ((K e).factor_pos x).le hh
      rw [← h] at hpos
      exact nonneg_of_mul_nonneg_right hpos (hfactor e x)
  have goodLabel (e : U × V) : ∃ i, 0 ≤ p.drift e i := by
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (p.v e) Finset.univ_nonempty
    refine ⟨i,?_⟩
    have sign : isBad p e i = true := by
      rw [eqBad]
      exact decide_eq_true (minimum_is_bad (K e) (p.v e) i fun j => hi j (Finset.mem_univ _))
    exact of_decide_eq_true sign
  choose i hi using goodLabel
  let y : {z : Labels S // p.Valid Prod.fst Prod.snd z} :=
    ⟨fun e => (i e,0), cleared_valid p _ _ (fun e _ _ => hi e)⟩
  let B := ∑ e, p.w e
  let ξ := residualNorm Prod.fst Prod.snd p.w pL pR
  let g := B-ξ
  have hB : 0 ≤ B := Finset.sum_nonneg fun e _ => R.w_nonneg e
  have hξ : 0 ≤ ξ := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have dual := matching_dual ch acts Prod.fst Prod.snd p.w pL pR p.v R.w_nonneg hL hR R.v_nonneg hacts
    (fun e k d hd => by linarith [R.feasible e k d hd, R.model_drift e k d hd])
  have upper (z) : optimalAverage (ch.model acts) z ≤ 3*B+ξ :=
    optimal_average_upper _ _ _ _ _ dual.1 dual.2 (post_step R s y).1 (by linarith) z
  obtain ⟨C,hC,hcost⟩ := queue_clearing K ch p.v H
  rw [← eqBad] at hcost
  obtain ⟨D₀,hD₀,post⟩ := post_bounds R s
  intro ε η hε hη hres
  have heta : η ≤ 1 := hη.trans ((div_le_one (by linarith)).mpr (by linarith))
  have hg : 0 ≤ g := sub_nonneg.mpr (hres.trans ((mul_le_mul_of_nonneg_right heta hB).trans_eq (one_mul B)))
  let L := ((retainedQueue p).map C).sum
  have hL' : 0 ≤ L := List.sum_nonneg (by
    simpa only [List.forall_mem_map] using fun e (_ : e ∈ retainedQueue p) => hC e)
  have cost : ∀ n z₀, n*g-D₀-g*L ≤
      queueEarned ch p (clearingPay ch) (runAfter s ch) n (retainedQueue p) z₀ := by
    intro n z₀
    have hh := cleared_reward ch p Prod.fst Prod.snd (clearingPay ch) (runAfter s ch) g D₀ hD₀
      (fun z e => Finset.sum_nonneg fun j _ => (mean_bounds ch z j).1) post
      n (retainedQueue p) z₀ (full_queue_invariant p z₀)
    have cc := mul_le_mul_of_nonneg_left (hcost n (retainedQueue p) z₀) hg
    change _ ≤ g*L at cc
    linarith only [hh,cc]
  refine ⟨(3+ε)*(D₀+g*L),mul_nonneg (by linarith) (add_nonneg hD₀ (mul_nonneg hg hL')),?_⟩
  intro n z z₀
  have approx := approximation_from_residual B ξ η ε _ g hB hε hη hres (upper z) le_rfl
  have h₁ := mul_le_mul_of_nonneg_left approx (Nat.cast_nonneg (α := ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_left (cost n z₀) (show 0 ≤ 3+ε by linarith)
  linarith only [h₁,h₂]

#print axioms initialized_bpm

theorem initialized_exact_bpm : InitializedExactBPMStatement := by
  intro U V A _ _ _ _ S D _ _ _ _ K ch acts hcard H hacts
  obtain ⟨pL,pR,q,hL,hR,_,hq,hres⟩ := balanced_planner K ch Prod.fst Prod.snd H
  obtain ⟨p,s,hs,hmin,hpow⟩ := initialized_bpm K ch acts pL pR hcard H hacts hL hR
  have heq : p.w = q.w := funext fun e => (hmin e).unique (hq e).1
  have hz : residualNorm Prod.fst Prod.snd p.w pL pR = 0 := by simpa only [heq] using hres
  exact ⟨pL,pR,p,s,hmin,hz,hs,by
    simpa only [add_zero] using hpow 0 0 le_rfl (by norm_num) (by simp [hz])⟩

#print axioms initialized_exact_bpm
end RestlessMatchings.Planning.BPM
