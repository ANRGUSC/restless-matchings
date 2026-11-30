import Statements.BPMTrueSlot
import Proofs.BPMScheduler

namespace RestlessMatchings.Planning.BPM

open RestlessMatchings.Prediction RestlessMatchings.BiasPerturbation
open scoped BigOperators

variable {U V E A : Type} [Fintype E] [DecidableEq E] {S : E → Type}

private theorem retained_credit {p : Prices S} {left : E → U} {right : E → V} (ch : Channels E S)
    (s : Schedule p left right) (ht : ∀ e k, 1 ≤ p.threshold e k) (y e) (he : e ∈ s.choose y) :
    credit ch p y.val (s.choose y) e =
      (ch.predictive y.val e).mean (p.v e) - p.lowerLocal ch e (y.val e) := by
  let μ := ch.predictive y.val e
  have hw := (Finset.mem_filter.mp ((s.maximal y).1 he)).2.1
  have hreset (x : S e) : p.lowerLocal ch e (x,0) = p.v e x - ch.reward e x := by
    simp [Prices.lowerLocal, hw, min_eq_left (ht e x)]
  have hμ : μ.mean (ch.reward e) + μ.mean (fun x => p.lowerLocal ch e (x,0)) = μ.mean (p.v e) := by
    rw [← μ.add]
    congr 1
    funext x
    rw [hreset]
    ring
  simpa only [credit, if_pos he, μ] using congrArg (· - p.lowerLocal ch e (y.val e)) hμ

theorem true_slot : TrueSlotStatement := by
  intro U V E A _ _ _ _ _ _ S _ _ P Q acts left right p pL pR s sp H u Λ p₀ ξ B₀
    hr hm hcards hsize hPL hPR R hu hΛ hp₀ htv hb hosc hspan hξ y
  dsimp only
  let B := ∑ e, p.w e
  let gdual := (∑ u, pL u) + (∑ v, pR v) + B
  let cost := (H : ℝ) * (1+Λ) * u
  have hgoal (z : Labels S) (a : A) : score (P.model acts) sp.bias z a ≤
      score (Q.model acts) sp.bias z a + cost := by
    let M := acts a
    let f := fun obs => sp.bias (after z M obs)
    have h := matching_score_difference (P.predictive z) (Q.predictive z) u hu (htv z)
      (aged z) (fun _ x => (x,0)) sp.bias Λ hΛ hosc Q.reward Q.bounded M.toList H
      (by simpa [M] using hcards a)
    simp only [Prediction.reward, Finset.sum_map_toList] at h
    change |(∑ e ∈ M, (P.predictive z e).mean (Q.reward e)) -
      (∑ e ∈ M, (Q.predictive z e).mean (Q.reward e))| +
      |(productLaw (P.predictive z) M.toList).mean f -
       (productLaw (Q.predictive z) M.toList).mean f| ≤ cost at h
    change (∑ e ∈ M, (P.predictive z e).mean (P.reward e)) +
      (productLaw (P.predictive z) M.toList).mean f ≤
      (∑ e ∈ M, (Q.predictive z e).mean (Q.reward e)) +
      (productLaw (Q.predictive z) M.toList).mean f + cost
    rw [hr]
    linarith [le_abs_self ((∑ e ∈ M, (P.predictive z e).mean (Q.reward e)) -
      (∑ e ∈ M, (Q.predictive z e).mean (Q.reward e))), le_abs_self
      ((productLaw (P.predictive z) M.toList).mean f - (productLaw (Q.predictive z) M.toList).mean f)]
  have gain : sp.gain - cost ≤ gdual := by
    have upper := matching_dual Q acts left right p.w pL pR p.v R.w_nonneg hPL hPR R.v_nonneg hm
      (fun e k d hd => by linarith [R.feasible e k d hd, R.model_drift e k d hd])
    apply gain_of_block_floor (Q.model acts) sp.select y.val _ B₀ gdual _
      (upper_gain_of_dual _ _ _ _ upper.1 upper.2)
    intro n
    have hf := block_lower (Q.model acts) sp.select sp.bias (sp.gain-cost) (sp.bias y.val + B₀)
      (fun z => by linarith [hb z y.val])
      (fun z => by linarith [sp.attain z, hgoal z (sp.select z)]) n y.val
    linarith
  let M := s.choose y
  let ξ' := residualNorm left right p.w pL pR
  have hbudget : gdual ≤ 3 * B + ξ' ∧ B - ξ' ≤ ∑ e, credit Q p y.val M e := by
    apply residual_budgets left right p.w _ pL pR (p.eligible y.val) M R.w_nonneg (s.maximal y)
      (fun e he => play_credit R s y e he)
    · intro e hel hn
      have hh := (Finset.mem_filter.mp hel).2
      have notgood : ¬ p.drift e (y.val e).1 < 0 := fun hg =>
        hn (s.serve_good _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.1, hg⟩))
      have hold := hh.2.resolve_left notgood
      rw [idle_credit s y e hn, if_neg (fun h => (not_lt_of_ge hold) h.2)]
    · intro e hel
      have hn : e ∉ s.choose y := fun he => hel ((s.maximal y).1 he)
      rw [idle_credit s y e hn]
      by_cases hw : 0 < p.w e
      · have ht : age y.val e < p.threshold e (y.val e).1 := by
          by_contra! ht
          exact hel (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, Or.inr ht⟩)
        rw [if_pos ⟨hw, ht⟩]
      · rw [if_neg (fun h => hw h.1)]
        exact le_of_not_gt hw
  have equalPotential : p.lowerLocal P = p.lowerLocal Q := by
    funext e x
    simp only [Prices.lowerLocal, hr]
  have change_le (e : E) : credit Q p y.val M e ≤ credit P p y.val M e +
      (if e ∈ M then (1 / p₀) * u else 0) := by
    by_cases he : e ∈ M
    · rw [retained_credit Q s R.threshold_pos y e he, retained_credit P s R.threshold_pos y e he,
        equalPotential, if_pos he]
      have hw := (Finset.mem_filter.mp ((s.maximal y).1 he)).2.1
      have h := tv_test_span (P.predictive y.val e) (Q.predictive y.val e) (htv y.val e)
        (by positivity : 0 ≤ 1 / p₀) (p.v e) (hspan e hw)
      linarith [neg_le_abs ((P.predictive y.val e).mean (p.v e) - (Q.predictive y.val e).mean (p.v e))]
    · simp [credit, he, equalPotential]
  have transfer := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset E)) => change_le e)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul] at transfer
  have hsize' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsize y) :
    (M.card : ℝ) ≤ H) (show 0 ≤ (1/p₀)*u by positivity)
  let φ := globalPotential (p.lowerLocal Q)
  have hpay : (∑ e, credit P p y.val M e) + φ y.val ≤
      score (s.model P) (fun z => φ z.val) y () := by
    let raw := P.model (fun a : Finset E => a)
    have hid : (∑ e, credit P p y.val M e) + φ y.val = score raw φ y.val M := by
      dsimp only [φ]
      rw [← equalPotential, additive_score]
      change (∑ e, credit P p y.val M e) + (∑ e, p.lowerLocal P e (y.val e)) = _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun e _ => sub_add_cancel _ _)
    rw [hid]
    exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (s.pad_contains y)
      (fun e _ _ => (mean_bounds P y.val e).1)) le_rfl
  change _ ≤ score (s.model P) (fun z => φ z.val) y () - φ y.val
  change ξ' ≤ ξ at hξ
  dsimp only [cost] at gain
  simp only [div_eq_mul_inv] at transfer hsize' ⊢
  linarith only [hbudget.1, hbudget.2, hξ, gain, transfer, hsize', hpay]

#print axioms true_slot

end RestlessMatchings.Planning.BPM
