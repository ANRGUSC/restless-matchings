import Statements.RedrawRuntimeSavedSlot
import Proofs.RedrawRuntimePadding
import Proofs.BPMRuntimeDeploy

namespace RestlessMatchings.RedrawRuntime
open Planning BPM BPMRuntime

private theorem sumConstant {A : Type} (xs : List A) (f : ℕ) : (xs.map fun _ => f).sum = xs.length*f := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_mul xs.length 1 _,Nat.one_mul]; omega

theorem learnerSavedSlot : LearnerSavedSlot := by
  intro U V _ _ _ _ s d K rows p sched order covers card greedyRule pw pd pt W H init one ho wide small budget tables
  let t := fun e => savedEdgeTable W (rows e)
  have read (e) := readSolvedPlan (s e) (d e) (K e) (rows e) W (wide e)
  have stored := saveGraphTablesOn t (fun _ => init) (fun e => (read e).1.trans (budget e)) order
  have flat := sumConstant order
  refine ⟨stored.2.trans_eq (by rw [flat]),?_⟩
  intro z l r il ir input labels
  let recd := fun e => resolvedSlotRow one (input e).id (input e).age (input e).edge (t e).1
  let key := fun e : U × V => (l e.1,r e.2)
  have correct (e) := (read e).2 (z.val e).1 one (input e).id (input e).age (input e).edge ho (labels e).1
  let B := 5*W+13+(H+2)*(20*W+12)
  have lookup := gatherSlotRowsOn one input (fun e => (t e).1) (fun _ => B) (fun e =>
    (correct e).2.2.2.2.2.trans (by dsimp only [B]; gcongr; exact small e)) order
  have keys (e) : (recd e).1.edge = key e := (correct e).1.trans (labels e).2.2.1
  have actual := designatedSlotCost p z.val order W (2^W-1) (fun e => (recd e).1)
    (fun e _ => (correct e).1 ▸ (labels e).2.2.2) (by
      intro e _
      obtain ⟨_,av,ret,neg,th,_⟩ := correct e
      rw [pw,pd,pt]
      refine ⟨ret,neg,th,av ▸ (labels e).2.1,?_⟩
      have cap := word_bound (recd e).1.threshold
      change (recd e).1.threshold.value = (rows e).time (z.val e).1 at th
      omega)
  let records := order.map (fun e => (recd e).1)
  let first := slotPlan records
  have seedEq : (order.filter (fun e => decide (e ∈ p.good z.val))).toFinset = p.good z.val := by ext e; simp [covers]
  have mapSet (ys : List (U × V)) : (ys.map key).toFinset = ys.toFinset.image key := by ext e; simp
  have retained : first.1.toFinset=(sched.choose z).image key := by
    have selected := actual.1
    try dsimp only at selected
    simp_rw [keys] at selected
    rw [mapSet,seedEq] at selected
    rw [(greedyRule z).1]
    exact selected.trans (greedy_image _ _ l r il ir _ _)
  obtain ⟨canonical,priority,fill⟩ := paddedPriorityExecution p order covers card
  have firstEq : canonical.choose z = sched.choose z := (priority z).1.trans (greedyRule z).1.symm
  have lastEq : canonical.pad z = sched.pad z := by rw [(priority z).2.1,(greedyRule z).2.1,firstEq]
  have length : first.1.length ≤ 2*order.length := by simpa [first,records] using designatedListLength records
  have labelWidth (e) : (key e).1.length ≤ W ∧ (key e).2.length ≤ W := by
    rw [←show (input e).edge = key e from (labels e).2.2.1]
    exact (labels e).2.2.2
  obtain ⟨filled,work⟩ := fill z W l r il ir (fun e _ => labelWidth e) first.1 (firstEq ▸ retained) length
  have firstWork := actual.2
  have gatherWork := lookup.2
  rw [flat] at gatherWork
  have inputKeys : (order.map input).map SlotInput.edge = order.map key := by simp [List.map_map,Function.comp_def,(labels _).2.2.1,key]
  dsimp only [runPaddedSlot,deploySlot]
  rw [stored.1,lookup.1,inputKeys]
  refine ⟨retained,filled.trans (congrArg _ lastEq),?_⟩
  change (gatherSlotRows one (order.map input) (order.map fun e => (t e).1)).2+
    first.2+1+(MatchingCost.scan (order.map key) first.1).2+1 ≤ _
  dsimp only [B] at gatherWork
  nlinarith only [gatherWork,firstWork,work]

#print axioms learnerSavedSlot
end RestlessMatchings.RedrawRuntime
