import Statements.RedrawRuntimePadding
import Proofs.BPMRuntimeDesignation

namespace RestlessMatchings.RedrawRuntime
open Planning BPM BPMRuntime

noncomputable def priorityPaddedSchedule {U V : Type} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {S : U × V → Type} (p : Prices S)
    (order : List (U × V)) (covers : ∀ e, e ∈ order) (card : Fintype.card U ≤ Fintype.card V) :
    Schedule p Prod.fst Prod.snd := by
  let pick := fun z : {z : Labels S // p.Valid Prod.fst Prod.snd z} =>
    greedy Prod.fst Prod.snd (order.filter (fun e => decide (e ∈ p.eligible z.val))) (p.good z.val)
  have chosen (z : {z : Labels S // p.Valid Prod.fst Prod.snd z}) :
      p.good z.val ⊆ pick z ∧ MaximalMatching Prod.fst Prod.snd (p.eligible z.val) (pick z) := by
    apply greedy_completion_in_order _ _ _ _ _ (by simp [covers]) z.property.1
    intro e he
    obtain ⟨hw,hd⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,Or.inl hd⟩
  exact {
    choose := pick
    pad := fun z => greedy Prod.fst Prod.snd order (pick z)
    maximal := fun z => (chosen z).2
    serve_good := fun z => (chosen z).1
    pad_contains := fun z => (complete_padding_in_order card order covers (pick z) (chosen z).2.2.1).1
    pad_matching := fun z => (complete_padding_in_order card order covers (pick z) (chosen z).2.2.1).2.1 }

theorem paddedPriorityExecution : PaddedPriorityExecution := by
  intro U V _ _ _ _ S p order covers card
  let sched := priorityPaddedSchedule p order covers card
  have spec : PriorityGreedy order sched := fun z =>
    ⟨rfl,rfl,(complete_padding_in_order card order covers (sched.choose z) (sched.maximal z).2.1).2.2⟩
  refine ⟨sched,spec,?_⟩
  intro z w l r il ir bounds key designated actual size
  have widths (x) (hx : x ∈ order.map key) : x.1.length ≤ w ∧ x.2.length ≤ w := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact bounds j hj
  obtain ⟨eqn,time⟩ := MatchingCost.scanCost (order.map key) designated w widths
  have image := greedy_image Prod.fst Prod.snd l r il ir order (sched.choose z)
  refine ⟨?_,?_⟩
  · dsimp only at image
    rw [eqn,actual,(spec z).2.1]
    exact image
  · simp only [List.length_map] at time
    exact time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by omega)) _)) _)

theorem designatedListLength {w : ℕ} (rs : List (SlotRow w)) :
    (slotPlan rs).1.length ≤ 2*rs.length := by
  have lengths (xs : List (SlotRow w)) : (slotLists xs).1.length ≤ xs.length ∧
      (slotLists xs).2.1.length ≤ xs.length := by
    induction xs with
    | nil => simp [slotLists]
    | cons x xs ih =>
      cases h : slotLists xs with
      | mk es rest =>
        obtain ⟨gs,cost⟩ := rest
        simp only [h] at ih
        simp only [slotLists,h,List.length_cons]
        split <;> split <;> (try simp only [List.length_cons]) <;> omega
  have scan (cs seed : List MatchingCost.Edge) : (MatchingCost.scan cs seed).1.length ≤ cs.length+seed.length := by
    induction cs generalizing seed with
    | nil => simp [MatchingCost.scan]
    | cons e es ih =>
      simp only [MatchingCost.scan,List.length_cons]
      cases h : (MatchingCost.occupied e seed).1 <;>
        simp only [Bool.false_eq_true, Bool.true_eq, ite_false, ite_true] <;>
        first | exact (ih seed).trans (by omega) | simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (e::seed)
  have bound := scan (slotLists rs).1 (slotLists rs).2.1
  change (MatchingCost.scan (slotLists rs).1 (slotLists rs).2.1).1.length ≤ 2*rs.length
  obtain ⟨c,s⟩ := lengths rs
  omega

#print axioms paddedPriorityExecution
#print axioms designatedListLength
end RestlessMatchings.RedrawRuntime
