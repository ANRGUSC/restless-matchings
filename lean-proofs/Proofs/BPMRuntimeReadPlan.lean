import Statements.BPMRuntimeReadPlan
import Proofs.BPMRuntimeStateRows
import Proofs.BPMRuntimePass
import Proofs.BPMRuntimeLabelAccess

namespace RestlessMatchings.Planning.BPMRuntime

private theorem mat {W} (xs : List (StoredState W × ℕ)) (C : ℕ) (h : ∀ x∈xs,x.2 ≤ C) :
    (materializeCells xs).1 = xs.map Prod.fst ∧
    (materializeCells xs).2 ≤ 1+xs.length*(C+W+4) := by
  induction xs with
  | nil => simp [materializeCells]
  | cons x xs ih =>
    have ⟨val,cost⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [materializeCells,List.map_cons,List.length_cons,val,Nat.succ_mul]
    exact ⟨trivial,by nlinarith only [cost,h x List.mem_cons_self]⟩

theorem readSolvedPlan : ReadSolvedPlan := by
  intro s d K x W wide table
  let budget := stateRowBudget s d (stateWidth s x.bits)
  let source := fun i => solvedStateRow x i
  have facts (i : Fin (s+1)) := solvedStateRows s d K x i
  have sized (i : Fin (s+1)) := resizeWord_correct W (source i).1.threshold wide
  have cost (i : Fin (s+1)) : (wideCell W x i).2 ≤ budget+3*W+3 := by
    change (source i).2 + (resizeWord W (source i).1.threshold).2 + 2 ≤ _
    have sc : (source i).2 ≤ budget := (facts i).2.2.2
    have := (sized i).2
    omega
  have res := mat (List.ofFn (wideCell W x)) (budget+3*W+3) (by
    intro c m; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m; exact cost i)
  change table.1 = _ ∧ table.2 ≤ _ at res
  rw [List.map_ofFn,List.length_ofFn] at res
  constructor
  · exact res.2.trans_eq (by dsimp only [budget]; ring)
  intro i one id current edge ho hi
  obtain ⟨index,steps⟩ := (labelAccessCost W one one ho (by omega)).1 table.1 ⟨false,false,one⟩ id
  have val : (readState one ⟨false,false,one⟩ id table.1).1 = (wideCell W x i).1 := by
    rw [index,res.1,hi]
    have bound : i.val < (List.ofFn (Prod.fst ∘ wideCell W x)).length := by simpa only [List.length_ofFn] using i.isLt
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some,List.getElem_ofFn]
    rfl
  dsimp only [resolvedSlotRow]
  rw [val]
  have size : table.1.length=s+1 := by simp [res.1]
  rw [size] at steps
  refine ⟨rfl,rfl,(facts i).1,(facts i).2.1,(sized i).1.trans (facts i).2.2.1,?_⟩
  simpa only [Nat.add_assoc] using (show (readState one ⟨false,false,one⟩ id table.1).2 + 4*W+8 ≤ 5*W+13+(s+1+1)*(20*W+12) by omega)

#print axioms readSolvedPlan
end RestlessMatchings.Planning.BPMRuntime
