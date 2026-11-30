import Statements.BPMRuntimeReward
import Proofs.BPMRuntimeExtraction
import Proofs.CorrectedBPM

namespace RestlessMatchings.Planning.BPMRuntime
open BPM

private theorem solved_row {s d K} (x : @SolvedEdge s d K) (i : Fin (s+1)) :
    let u := fun j => (normalizedPotential x.potential j : ℝ)
    1 ≤ x.time i ∧ (0 < (x.excess : ℝ) →
      K.slack x.c x.excess u i (x.time i) = 0 ∧ (K.drift u i < 0 → x.time i = 1)) := by
  by_cases positive : 0 < x.excess
  · obtain ⟨_,_,_,spec⟩ := retainedEdgeExtraction s d x.bits K x.model x.c x.excess x.potential
      x.age x.rewards x.factors x.weights positive x.optimal x.feasible
      x.cBits x.excessBits x.rewardBits x.weightBits x.potentialBits x.endpointBits
    obtain ⟨t,computed,tight,_,early,_⟩ := spec i
    have heq : x.time i = K.age t := by simp [SolvedEdge.time,positive,computed]
    rw [heq]
    exact ⟨K.age_pos t, fun _ => ⟨tight, early⟩⟩
  · have nonpos : (x.excess : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt positive
    exact ⟨by simp [SolvedEdge.time,positive], fun h => False.elim (nonpos.not_gt h)⟩

theorem rulesFromLP {U V E : Type} {s d : E → ℕ}
    (K : ∀ e, ThresholdData (Fin (s e+1)) (Fin (d e)))
    (ch : Channels E (fun e => Fin (s e+1))) (left : E → U) (right : E → V)
    (rows : ∀ e, SolvedEdge (K e)) (pL : U → ℝ) (pR : V → ℝ)
    (H : Represents K ch) (prices : ∀ e, ((rows e).c : ℝ) = pL (left e)+pR (right e)) :
    LocalRules ch (pricesFromLP rows) left right pL pR := by
  let p := pricesFromLP rows
  have feas (e) : (K e).Feasible (rows e).c (rows e).excess (p.v e) := by
    let x := rows e
    have lp := ((LocalLP.localPriceReduction _ _ (K e) x.model x.c x.age x.rewards x.factors x.weights).1
      x.excess (fun j => (x.potential j : ℝ))).mp x.feasible
    have shift := (normalization_spec (K e) x.potential).2.2
    intro i n hn
    change 0 ≤ (K e).slack x.c x.excess (fun j => (normalizedPotential x.potential j : ℝ)) i n
    simpa only [ThresholdData.slack,shift] using lp.2 i n hn
  refine ⟨fun e => (rows e).optimal.1.1, ?_, fun e => (K e).factor_mono,
    fun e i n hn => represented_drift H e i n hn (p.v e), ?_,
    fun e i => (solved_row (rows e) i).1, ?_, ?_⟩
  · intro e i
    change (0:ℝ) ≤ (normalizedPotential (rows e).potential i : ℝ)
    exact_mod_cast (normalization_spec (K e) (rows e).potential).1 i
  · intro e i n hn
    have h := feas e i n hn
    unfold ThresholdData.slack at h
    rw [prices,H.reward] at h
    change ch.reward e i + (K e).factor i n * (K e).drift (p.v e) i ≤
      pL (left e)+pR (right e)+n*((rows e).excess:ℝ)
    linarith
  · intro e i hpos
    have h := ((solved_row (rows e) i).2 hpos).1
    unfold ThresholdData.slack at h
    rw [prices,H.reward] at h
    change pL (left e)+pR (right e)+((rows e).time i:ℝ)*((rows e).excess:ℝ) =
      ch.reward e i + (K e).factor i ((rows e).time i) *
        (K e).drift (fun j => (normalizedPotential (rows e).potential j : ℝ)) i
    linarith
  · intro e i hw
    exact ((solved_row (rows e) i).2 hw).2

theorem scheduleFromLocalLPs : ScheduleFromLocalLPs := by
  classical
  intro U V E A _ _ _ _ _ _ _ s d K ch left right acts rows pL pR order covers H ha prices hl hr
  have rules := rulesFromLP K ch left right rows pL pR H prices
  let p := pricesFromLP rows
  let pick := fun z : {z : Labels (fun e => Fin (s e+1)) // p.Valid left right z} =>
    greedy left right (order.filter fun e => decide (e ∈ p.eligible z.val)) (p.good z.val)
  have valid (z : {z : Labels (fun e => Fin (s e+1)) // p.Valid left right z}) :
      p.good z.val ⊆ pick z ∧ MaximalMatching left right (p.eligible z.val) (pick z) := by
    apply greedy_completion_in_order _ _ _ _ _ (fun e => by simp [covers]) z.property.1
    intro e he
    have h := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,Or.inl h.2⟩
  let sched : Schedule p left right := ⟨pick,pick,fun z => (valid z).2,
    fun z => (valid z).1,fun _ => Finset.Subset.rfl,fun z => (valid z).2.2.1⟩
  exact ⟨rules,sched,fun _ => rfl,supplied_schedule_reward K ch left right acts H ha pL pR hl hr
    p rules (fun e => (K e).factor_pos) sched (fun _ => rfl)⟩

#print axioms scheduleFromLocalLPs

end RestlessMatchings.Planning.BPMRuntime
