import Statements.BPMRuntimeDesignation
import Proofs.BPMRuntimeReward
import Proofs.BPMRuntimeSlot

namespace RestlessMatchings.Planning.BPMRuntime
open BPM

private theorem vertex_image {E X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : E → X) (k : X → Y) (hk : Function.Injective k) (seed : Finset E) (x : E) :
    k (f x) ∈ seed.image (fun e => k (f e)) ↔ f x ∈ seed.image f := by
  simp only [Finset.mem_image]
  exact ⟨fun ⟨e,he,h⟩ => ⟨e,he,hk h⟩,fun ⟨e,he,h⟩ => ⟨e,he,congrArg k h⟩⟩

theorem greedy_image {U V E : Type} [DecidableEq U] [DecidableEq V] [DecidableEq E]
    (left : E → U) (right : E → V) (l : U → List Bool) (r : V → List Bool)
    (hl : Function.Injective l) (hr : Function.Injective r) (order : List E) (seed : Finset E) :
    let key := fun e => (l (left e),r (right e))
    greedy Prod.fst Prod.snd (order.map key) (seed.image key) =
      (greedy left right order seed).image key := by
  induction order generalizing seed with
  | nil => rfl
  | cons e es ih =>
    dsimp only [List.map_cons,greedy]
    simp only [Finset.image_image,Function.comp_def,vertex_image left l hl,vertex_image right r hr]
    split
    · apply ih
    · simpa only [Finset.image_insert] using ih (insert e seed)

theorem costedDesignationWithPriority (showOrder : Bool) : CostedDesignationWithPriority showOrder := by
  intro U V E A _ _ _ _ _ _ _ s d K ch left right acts rows pL pR order covers H ha price hl hr
  obtain ⟨_,sched,greedy,_,reward⟩ :=
    scheduleFromLocalLPs K ch left right acts rows pL pR order covers H ha price hl hr
  refine ⟨sched,withPriority_intro showOrder greedy ⟨reward,?_⟩⟩
  intro z w cap record l r il ir key widths agree
  obtain ⟨same,charge⟩ := designatedSlotCost (pricesFromLP rows) z.val order w cap record widths agree
  let p := pricesFromLP rows
  have seed : (order.filter fun e => decide (e ∈ p.good z.val)).toFinset = p.good z.val := by
    ext e
    simp [covers]
  have image := greedy_image left right l r il ir
    (order.filter fun e => decide (e ∈ p.eligible z.val)) (p.good z.val)
  dsimp only at image
  refine ⟨?_,charge⟩
  rw [greedy]
  have mapSeed (ys : List E) (f : E → MatchingCost.Edge) :
      (ys.map f).toFinset = ys.toFinset.image f := by ext x; simp
  change _ = BPM.greedy Prod.fst Prod.snd
    ((order.filter fun e => decide (e ∈ p.eligible z.val)).map (fun e => (record e).edge))
    (((order.filter fun e => decide (e ∈ p.good z.val)).map (fun e => (record e).edge)).toFinset) at same
  simp only [mapSeed,seed,key] at same ⊢
  exact same.trans image

theorem costedBPMDesignation : CostedBPMDesignation := costedDesignationWithPriority false

#print axioms costedBPMDesignation

end RestlessMatchings.Planning.BPMRuntime
