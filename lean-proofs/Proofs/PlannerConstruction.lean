import Statements.PlannerConstruction
import Proofs.LocalOptimum
import Proofs.Thresholds
import Proofs.BPMGreedy
import Proofs.BPMScheduler

namespace RestlessMatchings.Planning.BPM

open RestlessMatchings.Prediction
open scoped BigOperators

private theorem normalized_rows {S D : Type} [Fintype S] [Fintype D] [Nonempty S]
    (K : ThresholdData S D) (c w : ℝ) (hc : 0 ≤ c) (opt : K.Minimizes c w) :
    ∃ (v : S → ℝ) (t : S → D), (∀ i, 0 ≤ v i) ∧ (∃ i, v i = 0) ∧ K.Feasible c w v ∧
      ∀ i, 0 < w → K.slack c w v i (K.age (t i)) = 0 ∧ (K.drift v i < 0 → K.age (t i) = 1) := by
  classical
  by_cases hw : 0 < w
  · obtain ⟨v,hv,hmin,hfeas,ht⟩ := local_thresholds K c w hc hw opt
    choose t tight _ good using ht
    exact ⟨v,t,hv,hmin,hfeas,fun i _ => ⟨tight i, good i⟩⟩
  · obtain ⟨v, hv⟩ := opt.1.2
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
    let v' := fun i => v i - v m
    have hd (i : S) : K.drift v' i = K.drift v i := by
      unfold ThresholdData.drift
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [v']
      ring
    exact ⟨v',fun _ => K.first, fun i => sub_nonneg.mpr (hm i (Finset.mem_univ _)),
      ⟨m, sub_self _⟩, fun i n hi => by simpa only [ThresholdData.slack,hd] using hv i n hi,
      fun _ hp => (hw hp).elim⟩

private theorem represented_drift {E : Type} {S D : E → Type} [∀ e, Fintype (S e)]
    [∀ e, DecidableEq (S e)] {K : (e : E) → ThresholdData (S e) (D e)}
    {ch : Channels E S} (H : Represents K ch) (e : E) (i : S e) (n : ℕ) (hn : 1 ≤ n)
    (v : S e → ℝ) :
    (ch.row e i n).mean v - v i = (K e).factor i n * (K e).drift v i := by
  have one := H.row e i n hn (fun _ => 1)
  simp only [Law.constant, mul_one] at one
  have h : ∑ j, plannerEntry (K e) i n j * (v j-v i) =
      (K e).factor i n * (K e).drift v i := by
    rw [ThresholdData.drift, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : i = j
    · subst j; simp
    · simp only [plannerEntry, if_neg he]; ring
  rw [H.row e i n hn v]
  simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← one, one_mul] using h

theorem local_rules_data {U V E : Type} {S D : E → Type} [∀ e, Fintype (S e)]
    [∀ e, Nonempty (S e)] [∀ e, DecidableEq (S e)] [∀ e, Fintype (D e)]
    (K : (e : E) → ThresholdData (S e) (D e)) (ch : Channels E S)
    (left : E → U) (right : E → V) (pL : U → ℝ) (pR : V → ℝ)
    (H : Represents K ch) (hL : ∀ u, 0 ≤ pL u) (hR : ∀ v, 0 ≤ pR v) :
    ∃ p : Prices S, LocalRules ch p left right pL pR ∧
      (∀ e, (K e).Minimizes (pL (left e) + pR (right e)) (p.w e) ∧ ∃ i, p.v e i = 0) ∧
      (∀ e, (K e).Feasible (pL (left e) + pR (right e)) (p.w e) (p.v e)) ∧
      ∀ e i, 0 < p.factor e i 1 := by
  classical
  let c := fun e => pL (left e) + pR (right e)
  have hc (e : E) : 0 ≤ c e := add_nonneg (hL _) (hR _)
  have vals (e : E) := local_optimum (K e) (c e) (hc e)
    (show UnitTest (K e).reward from fun i => by simpa only [H.reward] using ch.bounded e i)
  choose w opt using vals
  choose v t vpos vmin vfeas tspec using fun e => normalized_rows (K e) (c e) (w e) (hc e) (opt e)
  let p : Prices S := ⟨w,v,fun e => (K e).drift (v e), fun e => (K e).factor,
    fun e i => (K e).age (t e i)⟩
  refine ⟨p, ⟨fun e => (opt e).1.1, vpos, fun e => (K e).factor_mono,
    fun e i n hn => represented_drift H e i n hn (v e), ?_, fun e i => (K e).age_pos (t e i),
    ?_, fun e i hw => (tspec e i hw).2⟩, fun e => ⟨opt e,vmin e⟩,
    vfeas,fun e => (K e).factor_pos⟩
  · intro e i n hn
    have h := vfeas e i n hn
    change (K e).slack (c e) (w e) (v e) i n ≥ 0 at h
    dsimp only [ThresholdData.slack, c] at h
    rw [H.reward] at h
    dsimp only [p]
    linarith
  · intro e i hw
    have h := (tspec e i hw).1
    dsimp only [ThresholdData.slack, c] at h
    rw [H.reward] at h
    dsimp only [p]
    linarith

theorem local_rules_exist : LocalRulesExistence := by
  intro U V E S D _ _ _ _ K ch left right pL pR H hL hR
  obtain ⟨p,R,hmin,_,_⟩ := local_rules_data K ch left right pL pR H hL hR
  exact ⟨p,R,hmin⟩

#print axioms local_rules_exist

end RestlessMatchings.Planning.BPM
