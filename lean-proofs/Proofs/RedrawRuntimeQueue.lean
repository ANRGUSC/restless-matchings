import Statements.RedrawRuntimeQueue

namespace RestlessMatchings.RedrawRuntime
open RedrawRegret MainRegret

private theorem sameBits (a b : List Bool) :
    ((MatchingCost.equalBits a b).1 = true ↔ a=b) ∧ (MatchingCost.equalBits a b).2 ≤ a.length+1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [MatchingCost.equalBits]
  | cons v vs ih =>
    cases b with
    | nil => simp [MatchingCost.equalBits]
    | cons t ts =>
      by_cases eq : v=t
      · subst t
        simp only [MatchingCost.equalBits,if_true,List.cons.injEq,true_and,List.length_cons]
        exact ⟨(ih ts).1,by have := (ih ts).2; omega⟩
      · simp [MatchingCost.equalBits,eq]

theorem queueWordExecution : QueueWordExecution := by
  intro m n _ _ S p y w key inject bound table
  let flag := fun e => decide (e ∈ y.todo)
  let encode := fun e => QueueCell.mk (key e) (flag e)
  have first (es : List (Edge m n)) :
      (queueHead (es.map encode)).1 = (firstFlag flag es).map key ∧
      (queueHead (es.map encode)).2 ≤ 1+es.length*(2*w+2) := by
    induction es with
    | nil => simp [queueHead,firstFlag]
    | cons e es ih =>
      obtain ⟨l,r⟩ := bound e
      dsimp only [encode] at ih
      cases h : flag e <;> simp only [List.map_cons,encode,queueHead,firstFlag,h,Bool.false_eq_true,
        ite_false,if_true,Option.map_some,List.length_cons,Nat.add_mul es.length 1 _,Nat.one_mul] <;>
        exact ⟨by first | exact ih.1 | rfl | trivial,by omega⟩
  have length : (queueOrder m n).length = m*n := by simp [queueOrder]
  refine ⟨?_,(first _).2.trans_eq (by rw [length]),?_⟩
  · intro active
    obtain ⟨e,he⟩ := Finset.card_pos.mp active
    obtain ⟨j,eqn,_⟩ := firstFlag_hit flag (queueOrder m n) ⟨e,queueOrder_mem e,by simpa [flag] using he⟩
    apply (first _).1.trans
    change (firstFlag flag (queueOrder m n)).map key = some (key ((firstFlag flag (queueOrder m n)).getD _))
    rw [eqn]; rfl
  · intro e he x clear test
    let next := fun j => QueueCell.mk (key j) (decide (j ∈ (stepInit y e he x).todo))
    have update (es : List (Edge m n)) : (updateQueue (key e) clear (es.map encode)).1 = es.map next ∧
        (updateQueue (key e) clear (es.map encode)).2 ≤ 1+es.length*(4*w+8) := by
      induction es with
      | nil => simp [updateQueue]
      | cons j js ih =>
        have l := sameBits (key e).1 (key j).1
        have r := sameBits (key e).2 (key j).2
        have eq : ((MatchingCost.equalBits (key e).1 (key j).1).1 &&
            (MatchingCost.equalBits (key e).2 (key j).2).1) = decide (e=j) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true,decide_eq_true_eq,l.1,r.1]
          exact ⟨fun ⟨a,b⟩ => inject (Prod.ext a b),by rintro rfl; simp⟩
        have flags : (flag j && !(clear && (MatchingCost.equalBits (key e).1 (key j).1).1 &&
            (MatchingCost.equalBits (key e).2 (key j).2).1)) = decide (j ∈ (stepInit y e he x).todo) := by
          rw [Bool.and_assoc,eq,test]
          by_cases bad : 0 ≤ p.drift e x <;> by_cases same : e=j
          · subst j; simp [flag,stepInit,bad]
          · simp [flag,stepInit,bad,same,Ne.symm same]
          · subst j; simp [flag,stepInit,bad]
          · simp [flag,stepInit,bad,same]
        obtain ⟨ej,ek⟩ := bound j
        obtain ⟨ee,ef⟩ := bound e
        dsimp only [encode] at ih
        simp only [encode,List.map_cons,updateQueue,ih.1,flags,List.length_cons,Nat.add_mul js.length 1 _,Nat.one_mul]
        exact ⟨rfl,by omega⟩
    exact ⟨(update _).1,(update _).2.trans_eq (by rw [length])⟩

#print axioms queueWordExecution
end RestlessMatchings.RedrawRuntime
