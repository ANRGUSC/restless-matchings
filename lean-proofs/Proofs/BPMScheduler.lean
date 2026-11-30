import Statements.BPMScheduler
import Proofs.BPMModel
import Mathlib.Tactic.Linarith

namespace RestlessMatchings.Planning.BPM

open RestlessMatchings.Prediction
open scoped BigOperators

variable {U V E : Type} [Fintype E] [DecidableEq E] {S : E → Type}
variable {ch : Channels E S} {p : Prices S} {left : E → U} {right : E → V}
variable {pL : U → ℝ} {pR : V → ℝ}

noncomputable def credit (ch : Channels E S) (p : Prices S)
    (z : Labels S) (M : Finset E) (e : E) : ℝ :=
  (if e ∈ M then (ch.predictive z e).mean (ch.reward e) +
    (ch.predictive z e).mean (fun x => p.lowerLocal ch e (x,0))
  else p.lowerLocal ch e (aged z e)) - p.lowerLocal ch e (z e)

theorem play_credit (R : LocalRules ch p left right pL pR)
    (s : Schedule p left right) (y) (e : E) (he : e ∈ s.choose y) :
    pL (left e) + pR (right e) + p.w e ≤ credit ch p y.val (s.choose y) e := by
  let z := y.val
  let k := (z e).1
  let t := p.threshold e k
  let n := age z e
  let μ := ch.predictive z e
  have hready := (Finset.mem_filter.mp ((s.maximal y).1 he)).2
  change 0 < p.w e ∧ (p.drift e k < 0 ∨ t ≤ n) at hready
  have onset (x : S e) : p.lowerLocal ch e (x,0) = p.v e x - ch.reward e x := by
    simp [Prices.lowerLocal, hready.1, min_eq_left (R.threshold_pos e x)]
  have hμ : μ.mean (ch.reward e) + μ.mean (fun x => p.lowerLocal ch e (x,0)) = μ.mean (p.v e) := by
    rw [← μ.add]
    congr 1
    funext x
    rw [onset]
    ring
  have hchange := R.model_drift e k n (Nat.succ_pos _)
  change μ.mean (p.v e) - p.v e k = _ at hchange
  have ht := R.tight e k hready.1
  have hraw : pL (left e) + pR (right e) + p.w e ≤ ch.reward e k + p.factor e k n * p.drift e k -
      p.w e * (((min n t : ℕ) : ℝ) - 1) := by
    by_cases hg : p.drift e k < 0
    · have hgood : e ∈ p.good z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hready.1, hg⟩
      have hrecent : n = 1 := by simp [n, age, y.property.2 e hgood, z]
      have hthreshold : t = 1 := R.good_threshold e k hready.1 hg
      change pL (left e) + pR (right e) + t * p.w e =
        ch.reward e k + p.factor e k t * p.drift e k at ht
      rw [hrecent, hthreshold]
      simpa only [hthreshold, Nat.cast_one, one_mul, min_self, sub_self, mul_zero, sub_zero]
        using ht.le
    · have hn := hready.2.resolve_left hg
      rw [min_eq_right hn]
      have hmon := mul_le_mul_of_nonneg_right
        (R.monotone e k (R.threshold_pos e k) (Nat.succ_pos _) hn) (le_of_not_gt hg)
      change p.factor e k t * p.drift e k ≤ p.factor e k n * p.drift e k at hmon
      change pL (left e) + pR (right e) + t * p.w e = ch.reward e k + p.factor e k t * _ at ht
      linarith
  change _ ≤ (if e ∈ s.choose y then μ.mean (ch.reward e) +
      μ.mean (fun x => p.lowerLocal ch e (x,0)) else _) - p.lowerLocal ch e (z e)
  rw [if_pos he, hμ]
  change _ ≤ μ.mean (p.v e) - (if 0 < p.w e then
    p.v e k + p.w e * (((min n t : ℕ) : ℝ) - 1) - ch.reward e k else 0)
  rw [if_pos hready.1]
  linarith

theorem idle_credit (s : Schedule p left right) (y) (e : E) (he : e ∉ s.choose y) :
    credit ch p y.val (s.choose y) e =
      if 0 < p.w e ∧ age y.val e < p.threshold e (y.val e).1 then p.w e else 0 := by
  unfold credit
  rw [if_neg he]
  by_cases hw : 0 < p.w e
  · by_cases hn : age y.val e < p.threshold e (y.val e).1
    · have hc : (y.val e).2 + 1 + 1 ≤ p.threshold e (y.val e).1 := hn
      have hp : 0 < p.w e ∧ age y.val e < p.threshold e (y.val e).1 := ⟨hw,hn⟩
      simp only [Prices.lowerLocal, aged, if_pos hw, if_pos hp, min_eq_left hc,
        min_eq_left (le_of_lt hn : (y.val e).2 + 1 ≤ _)]
      push_cast
      ring
    · have hc : p.threshold e (y.val e).1 ≤ (y.val e).2 + 1 := le_of_not_gt hn
      have hp : ¬(0 < p.w e ∧ age y.val e < p.threshold e (y.val e).1) := fun h => hn h.2
      simp only [Prices.lowerLocal, aged, if_pos hw, if_neg hp, min_eq_right hc,
        min_eq_right (le_trans hc (Nat.le_succ _)), sub_self]
  · simp [Prices.lowerLocal, aged, hw]

theorem mean_bounds (ch : Channels E S) (z : Labels S) (e : E) :
    0 ≤ (ch.predictive z e).mean (ch.reward e) ∧ (ch.predictive z e).mean (ch.reward e) ≤ 1 := by
  let μ := ch.predictive z e
  constructor
  · simpa only [Law.constant] using μ.mono (fun _ => 0) (ch.reward e) (fun x => (ch.bounded e x).1)
  · simpa only [Law.constant] using μ.mono (ch.reward e) (fun _ => 1) (fun x => (ch.bounded e x).2)

theorem scheduler_factor : SchedulerFactorStatement := by
  intro U V E A _ _ _ _ _ _ S _ ch acts left right p pL pR s ε η hM hPL hPR R hε hη hres
  let φ := p.lowerLocal ch
  let bound := fun e => ∑ k, (p.v e k + p.w e * (p.threshold e k : ℝ))
  have hbound (e : E) (x : S e × ℕ) : φ e x ≤ bound e := by
    have hnn (k : S e) : 0 ≤ p.v e k + p.w e * (p.threshold e k : ℝ) :=
      add_nonneg (R.v_nonneg _ _) (mul_nonneg (R.w_nonneg _) (Nat.cast_nonneg _))
    by_cases hw : 0 < p.w e
    · apply le_trans _ (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ x.1))
      have h := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (min_le_right (x.2+1) (p.threshold e x.1)) :
          ((min (x.2+1) (p.threshold e x.1) : ℕ) : ℝ) ≤ p.threshold e x.1) (R.w_nonneg e)
      simp only [φ, Prices.lowerLocal, if_pos hw]
      linarith [(ch.bounded e x.1).1]
    · simpa [φ, Prices.lowerLocal, hw, bound] using Finset.sum_nonneg
        (fun k (_ : k ∈ (Finset.univ : Finset (S e))) => hnn k)
  have upper := matching_dual ch acts left right p.w pL pR p.v R.w_nonneg hPL hPR R.v_nonneg hM
    (fun e k d hd => by
      have h := R.feasible e k d hd
      have hv := R.model_drift e k d hd
      linarith)
  let ψ := globalPotential (upperLocal ch p.w p.v)
  let lower := fun y : {z : Labels S // p.Valid left right z} => globalPotential φ y.val
  let credits := fun (y : {z : Labels S // p.Valid left right z}) => credit ch p y.val (s.choose y)
  apply certified_bpm_factor left right p.w pL pR (ch.model acts) (s.model ch) (fun _ => ())
    (fun y => p.eligible y.val) s.choose credits ψ lower (-(Fintype.card E : ℝ))
    (∑ e, bound e) (Fintype.card E : ℝ) ε η R.w_nonneg s.maximal
    (fun y e he => play_credit R s y e he) _ _ upper.1 upper.2 _ _ _ hε hη hres
  · intro y e hel hnot
    have hh := (Finset.mem_filter.mp hel).2
    have hgood : ¬ p.drift e (y.val e).1 < 0 := fun hg =>
      hnot (s.serve_good _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.1, hg⟩))
    have hold := hh.2.resolve_left hgood
    dsimp only [credits]
    rw [idle_credit s y e hnot, if_neg (fun h => (not_lt_of_ge hold) h.2)]
  · intro y e hel
    have hn : e ∉ s.choose y := fun he => hel ((s.maximal y).1 he)
    dsimp only [credits]
    rw [idle_credit s y e hn]
    by_cases hw : 0 < p.w e
    · have ht : age y.val e < p.threshold e (y.val e).1 := by
        by_contra! ht
        exact hel (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, Or.inr ht⟩)
      rw [if_pos ⟨hw, ht⟩]
    · rw [if_neg (fun h => hw h.1)]
      exact le_of_not_gt hw
  · intro y
    exact Finset.sum_le_sum fun e _ => hbound e (y.val e)
  · intro y
    let M := s.choose y
    let raw := ch.model (fun a : Finset E => a)
    have hraw : (∑ e, credits y e) + lower y = score raw (globalPotential φ) y.val M := by
      rw [additive_score]
      change (∑ e, credit ch p y.val M e) + (∑ e, φ e (y.val e)) = _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      exact sub_add_cancel _ _
    rw [hraw]
    exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (s.pad_contains y)
      (fun e _ _ => (mean_bounds ch y.val e).1)) le_rfl
  · intro y _
    calc
      (∑ e ∈ s.pad y, (ch.predictive y.val e).mean (ch.reward e)) ≤
          ∑ _e ∈ s.pad y, (1 : ℝ) :=
        Finset.sum_le_sum fun e _ => (mean_bounds ch y.val e).2
      _ ≤ (Fintype.card E : ℝ) := by simpa using
            (Nat.cast_le.mpr (s.pad y).card_le_univ : ((s.pad y).card : ℝ) ≤ Fintype.card E)

#print axioms scheduler_factor

end RestlessMatchings.Planning.BPM
