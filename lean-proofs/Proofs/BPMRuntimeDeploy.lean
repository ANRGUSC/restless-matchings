import Statements.BPMRuntimeDeploy
import Proofs.BPMRuntimeReadPlan
import Proofs.BPMRuntimeDesignation

namespace RestlessMatchings.Planning.BPMRuntime
open BPM
open scoped BigOperators

theorem storedGraphLength {w} (rows : List (List (StoredState w) × ℕ)) :
    (storeGraphTables rows).1.length=rows.length := by
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨table,c⟩ := p
    simp [storeGraphTables,ih]

theorem gatheredSlotLength {w} (one : Word w) (input : List (SlotInput w))
    (tables : List (List (StoredState w))) :
    (gatherSlotRows one input tables).1.length = min input.length tables.length := by
  induction input generalizing tables with
  | nil => simp [gatherSlotRows]
  | cons a as ih =>
    cases tables with
    | nil => simp [gatherSlotRows]
    | cons t ts =>
      simp [gatherSlotRows,ih,Nat.succ_min_succ]

theorem saveGraphTablesOn {w} {I : Type} (table : I → List (StoredState w) × ℕ) (B : I → ℕ)
    (bounds : ∀ i, (table i).2 ≤ B i) (is : List I) :
    (storeGraphTables (is.map table)).1 = is.map (fun i => (table i).1) ∧
    (storeGraphTables (is.map table)).2 ≤ 1+(is.map (fun i => B i+3)).sum := by
  induction is with
  | nil => simp [storeGraphTables]
  | cons i is ih => simp only [List.map_cons,storeGraphTables,List.sum_cons,ih.1]; exact ⟨trivial,by linarith only [ih.2,bounds i]⟩

theorem gatherSlotRowsOn {w} {I : Type} (one : Word w) (input : I → SlotInput w)
    (table : I → List (StoredState w)) (B : I → ℕ)
    (bounds : ∀ i, (resolvedSlotRow one (input i).id (input i).age (input i).edge (table i)).2 ≤ B i)
    (is : List I) :
    let result := gatherSlotRows one (is.map input) (is.map table)
    result.1 = is.map (fun i => (resolvedSlotRow one (input i).id (input i).age (input i).edge (table i)).1) ∧
    result.2 ≤ 1+(is.map (fun i => B i+3)).sum := by
  induction is with
  | nil => simp [gatherSlotRows]
  | cons i is ih => simp only [List.map_cons,gatherSlotRows,List.sum_cons,ih.1]; exact ⟨trivial,by linarith only [ih.2,bounds i]⟩

theorem deploymentWithPriority (showOrder : Bool) : DeploymentWithPriority showOrder := by
  intro U V A _ _ _ _ _ e s d K ch left right acts rows pL pR rep feasible prices hl hr p
  obtain ⟨sched,order,reward,slot⟩ := costedDesignationWithPriority true K ch left right acts rows pL pR (List.finRange e)
    (by simp) rep feasible prices hl hr
  refine ⟨sched,withPriority_intro showOrder order ⟨reward,?_⟩⟩
  intro W one ho wide tables
  let t := fun j => savedEdgeTable W (rows j)
  have read (j) := readSolvedPlan (s j) (d j) (K j) (rows j) W (wide j)
  have init := saveGraphTablesOn t _ (fun j => (read j).1) (List.finRange e)
  simp only [List.finRange,List.map_ofFn,List.sum_ofFn,Function.comp_def] at init
  change tables.1 = List.ofFn (fun j => (t j).1) ∧ tables.2 ≤ _ at init
  refine ⟨init.2,?_⟩
  intro z l r il ir input labels
  let record := fun j => resolvedSlotRow one (input j).id (input j).age (input j).edge (t j).1
  have correct (j) := (read j).2 (z.val j).1 one (input j).id (input j).age (input j).edge ho (labels j).1
  have lookup := gatherSlotRowsOn one input (fun j => (t j).1) _ (fun j => (correct j).2.2.2.2.2) (List.finRange e)
  simp only [List.finRange,List.map_ofFn,List.sum_ofFn,Function.comp_def] at lookup
  have keys (j) : (record j).1.edge = (l (left j),r (right j)) := (correct j).1.trans (labels j).2.2.1
  have actual := slot z W (2^W-1) (fun j => (record j).1) l r il ir keys
    (fun j _ => (correct j).1 ▸ (labels j).2.2.2) (by
      intro j _
      obtain ⟨_,age,ret,neg,th,_⟩ := correct j
      refine ⟨ret,neg,th,age ▸ (labels j).2.1,?_⟩
      have bnd := word_bound (record j).1.threshold
      change (record j).1.threshold.value = p.threshold j (z.val j).1 at th
      change p.threshold j (z.val j).1 ≤ 2^W-1
      omega)
  simp only [List.finRange,List.map_ofFn,List.length_ofFn,Function.comp_def] at actual
  dsimp only [deploySlot]
  rw [init.1,lookup.1]
  refine ⟨actual.1,?_⟩
  have sumEq : (∑ j, (5*W+13+(s j+2)*(20*W+12)+3)) =
      ∑ j, (5*W+16+(s j+2)*(20*W+12)) := by apply Finset.sum_congr rfl; intro j _; ring
  rw [←sumEq]
  linarith only [lookup.2,actual.2]

theorem deploySolvedPolicy : DeploySolvedPolicy := deploymentWithPriority false

#print axioms deploymentWithPriority
#print axioms deploySolvedPolicy
end RestlessMatchings.Planning.BPMRuntime
