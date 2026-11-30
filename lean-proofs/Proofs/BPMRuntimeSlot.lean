import Statements.BPMRuntimeSlot
import Proofs.BPMRuntimePolicy
import Proofs.MatchingCost

namespace RestlessMatchings.Planning.BPMRuntime

private theorem lists_spec {w : ℕ} {E : Type} (record : E → SlotRow w)
    (eligible good : E → Bool) (es : List E)
    (he : ∀ e ∈ es, ((record e).retained &&
      ((record e).negative || ((record e).age.atLeast (record e).threshold).1)) = eligible e)
    (hg : ∀ e ∈ es, ((record e).retained && (record e).negative) = good e) :
    let out := slotLists (es.map record)
    out.1 = (es.filter eligible).map (fun e => (record e).edge) ∧
    out.2.1 = (es.filter good).map (fun e => (record e).edge) ∧
    out.2.2 ≤ 1+es.length*(13*w+10) := by
  induction es with
  | nil => simp [slotLists]
  | cons e es ih =>
    obtain ⟨ee,gg,cc⟩ := ih (fun j hj => he j (List.mem_cons_of_mem _ hj))
      (fun j hj => hg j (List.mem_cons_of_mem _ hj))
    obtain ⟨_,bc⟩ := word_compare (record e).age (record e).threshold
    have e₁ := he e (by simp)
    have g₁ := hg e (by simp)
    dsimp only [List.map_cons,slotLists,List.length_cons]
    rw [e₁,g₁,ee,gg,List.filter_cons,List.filter_cons]
    constructor
    · cases eligible e <;> simp
    · constructor
      · cases good e <;> simp
      · rw [Nat.add_mul es.length 1 _,Nat.one_mul]
        linarith only [bc,cc]

theorem designatedSlotCost : DesignatedSlotCost := by
  intro E _ _ S p z es w cap record widths model
  let ok := fun e => decide (e ∈ p.eligible z)
  let good := fun e => decide (e ∈ p.good z)
  let encode := fun e => (record e).edge
  let eligible := (es.filter ok).map encode
  let seed := (es.filter good).map encode
  have hs := lists_spec record ok good es (by
    intro e he
    obtain ⟨ret,neg,th,age,cap'⟩ := model e he
    rw [ret,neg,(word_compare _ _).1,th,age]
    simp [ok,BPM.Prices.eligible,le_min_iff,cap']) (by
    intro e he
    obtain ⟨ret,neg,_⟩ := model e he
    rw [ret,neg]
    simp [good,BPM.Prices.good])
  obtain ⟨ei,gi,ci⟩ := hs
  have width {x} (h : x ∈ eligible) : x.1.length ≤ w ∧ x.2.length ≤ w := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact widths e (List.mem_filter.mp he).1
  obtain ⟨same,time⟩ := MatchingCost.scanCost eligible seed w fun _ => width
  have alen : eligible.length ≤ es.length := by simpa [eligible] using List.length_filter_le ok es
  have slen : seed.length ≤ es.length := by simpa [seed] using List.length_filter_le good es
  have count : eligible.length * (2+(2*w+3)*(seed.length+eligible.length)) ≤
      es.length*(2+(2*w+3)*(2*es.length)) :=
    Nat.mul_le_mul alen (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  change (slotPlan (es.map record)).1.toFinset = _ ∧ (slotPlan (es.map record)).2 ≤ _
  dsimp only [slotPlan]
  change _ = eligible at ei
  change _ = seed at gi
  rw [ei,gi]
  exact ⟨same,by linarith only [ci,time,count]⟩

#print axioms designatedSlotCost

end RestlessMatchings.Planning.BPMRuntime
