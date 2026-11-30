import Statements.QueueClearing
import Proofs.Clearing

namespace RestlessMatchings.Planning.BPM
open RestlessMatchings.Prediction
open scoped BigOperators

private def visit {S : Type} [Fintype S] (P : S → S → ℝ) (bad : S → Bool) (n : ℕ) (i : S) : ℝ :=
  ∑ k ∈ Finset.range n, survive P bad k i

private theorem visit_bad {S : Type} [Fintype S] (P : S → S → ℝ) (bad : S → Bool)
    (i : S) (hi : bad i = true) (n : ℕ) : visit P bad n i = 0 := by
  have hz (k : ℕ) : survive P bad k i = 0 := by cases k <;> simp [survive, hi]
  simp [visit,hz]

private theorem visit_good {S : Type} [Fintype S] (P : S → S → ℝ) (bad : S → Bool)
    (i : S) (hi : bad i = false) (n : ℕ) :
    visit P bad (n+1) i = 1 + ∑ j, P i j * visit P bad n j := by
  simp only [visit, Finset.sum_range_succ', survive, hi, Bool.false_eq_true, if_false,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

theorem queue_clearing : QueueClearingStatement := by
  intro E _ S D _ _ _ K ch v H
  classical
  let bad := fun (e : E) (x : S e) => decide (0 ≤ (K e).drift (v e) x)
  let P := fun (e : E) (i : S e) => plannerEntry (K e) i 1
  have per (e : E) : ∃ B : ℝ, ∀ i n, visit (P e) (bad e) n i ≤ B := by
    have nonneg (i j : S e) : 0 ≤ P e i j := by
      let f := fun x : S e => if x=j then (1:ℝ) else 0
      have h := (ch.row e i 1).mono (fun _ => 0) f (fun x => by dsimp [f]; split <;> norm_num)
      rw [Law.constant,H.row e i 1 le_rfl f] at h
      simpa [P,f,mul_ite] using h
    have norm (i : S e) : ∑ j, P e i j = 1 := by
      simpa only [P,Law.constant,mul_one] using (H.row e i 1 le_rfl (fun _ => 1)).symm
    have path (i j : S e) : Relation.ReflTransGen (fun x y => 0 < P e x y) i j := by
      have rel := (K e).connected i j
      induction rel with
      | refl => exact Relation.ReflTransGen.refl
      | @tail i j _ h ih =>
        by_cases he : i=j
        · simpa only [← he] using ih
        · apply ih.tail
          simpa only [P,plannerEntry,if_neg he] using (mul_pos ((K e).factor_pos i) h)
    obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ (v e) Finset.univ_nonempty
    apply clearing (P e) (bad e) nonneg norm _ path
    exact ⟨m, decide_eq_true (minimum_is_bad (K e) (v e) m (fun j => hm j (Finset.mem_univ _)))⟩
  choose B hB using per
  have bpos (e : E) : 0 ≤ B e := by
    simpa only [visit,Finset.range_zero,Finset.sum_empty] using hB e (Classical.arbitrary (S e)) 0
  let C := fun e => 1+B e
  have cpos (e : E) : 0 ≤ C e := add_nonneg zero_le_one (bpos e)
  have tails (es : List E) : 0 ≤ (es.map C).sum :=
    List.sum_nonneg (by simpa only [List.forall_mem_map] using fun e (_ : e ∈ es) => cpos e)
  refine ⟨C,cpos,?_⟩
  have both (T : ℕ) :
      (∀ es z, queueSlots ch bad T es z ≤ (es.map C).sum) ∧
      ∀ e es z, (z e).2 = 0 → bad e (z e).1 = false →
        queueSlots ch bad T (e::es) z ≤ (es.map C).sum + visit (P e) (bad e) T (z e).1 := by
    induction T with
    | zero => exact ⟨fun es _ => tails es,fun e es z _ _ => by simpa [queueSlots,visit] using tails es⟩
    | succ T ih =>
      have next (e : E) (es : List E) (z : Labels S) :
          queueSlots ch bad (T+1) (e::es) z ≤
            1 + ((es.map C).sum + (ch.predictive z e).mean (visit (P e) (bad e) T)) := by
        let μ := ch.predictive z e
        have h := μ.mono
          (fun x => queueSlots ch bad T (if bad e x then es else e::es) (clearingUpdate z e x))
          (fun x => (es.map C).sum + visit (P e) (bad e) T x) (fun x => by
            cases hh : bad e x with
            | false =>
              simpa only [hh,Bool.false_eq_true,if_false,clearingUpdate,Function.update_self] using
                (ih.2 e es (clearingUpdate z e x) (by simp [clearingUpdate])
                  (by simpa [clearingUpdate] using hh))
            | true =>
              simpa only [hh,if_true,visit_bad _ _ _ hh,add_zero] using
                (ih.1 es (clearingUpdate z e x)))
        rw [μ.add,μ.constant] at h
        exact add_le_add le_rfl h
      constructor
      · intro es z
        cases es with
        | nil => simp [queueSlots]
        | cons e es =>
          have h := (ch.predictive z e).mono (visit (P e) (bad e) T) (fun _ => B e)
            (fun x => hB e x T)
          rw [Law.constant] at h
          simp only [List.map_cons,List.sum_cons,C]
          linarith [next e es z]
      · intro e es z hz hg
        have hh := next e es z
        have pred : ch.predictive z e = ch.row e (z e).1 1 := by simp [Channels.predictive,age,hz]
        rw [pred,H.row e (z e).1 1 le_rfl] at hh
        rw [visit_good _ _ _ hg]
        simpa only [P,add_assoc,add_left_comm,add_comm] using hh
  exact fun T => (both T).1

#print axioms queue_clearing
end RestlessMatchings.Planning.BPM
