import SolverAudit.BPMSlotRegisters

namespace RestlessMatchings.NativeSolver.Binary
open Planning Planning.BPMRuntime Planning.BPM

structure ClearingCell (W : ℕ) where
  id : Word W
  edge : MatchingCost.Edge
  states : List (StoredState W)

def ClearingCell.retained {W} (x : ClearingCell W) := (x.states.head?.map StoredState.retained).getD false

/-- Scan the already saved state tables in graph order. A retained edge
copies its identifier, endpoints and full local table into the queue. -/
def queueFromCells {W} : List (ClearingCell W) → List (ClearingCell W) × ℕ
  | [] => ([],1)
  | x::xs =>
    let out := queueFromCells xs
    if x.retained then (x::out.1,out.2+W+x.edge.1.length+x.edge.2.length+x.states.length*(W+4)+8)
    else (out.1,out.2+4)

private theorem materializedStates {W} (xs : List (StoredState W × ℕ)) :
    (materializeCells xs).1 = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih => obtain ⟨a,c⟩ := x; simp [materializeCells,ih]

theorem savedQueueHead {s d K} (x : @SolvedEdge s d K) (W : ℕ) :
    let table := (savedEdgeTable W x).1
    table.length=s+1 ∧ (table.head?.map StoredState.retained).getD false=decide (0<(x.excess:ℝ)) := by
  dsimp only [savedEdgeTable]
  rw [materializedStates,List.map_ofFn]
  constructor
  · simp
  · rw [List.ofFn_succ]
    exact (solvedStateRows s d K x 0).1

private theorem queue_from {W I} (cell : I → ClearingCell W) (keep : I → Bool) (bound : ℕ)
    (correct : ∀ i,(cell i).retained=keep i)
    (cost : ∀ i,W+(cell i).edge.1.length+(cell i).edge.2.length+(cell i).states.length*(W+4)+8 ≤ bound)
    (is : List I) :
    let out := queueFromCells (is.map cell)
    out.1=(is.filter keep).map cell ∧ out.2 ≤ 1+is.length*bound := by
  induction is with
  | nil => simp [queueFromCells]
  | cons i is ih =>
    have hi := cost i
    simp only [List.map_cons,queueFromCells,List.filter_cons,correct,List.length_cons,Nat.succ_mul]
    cases keep i <;> simp [ih.1] <;> omega

def savedQueueCell {u v e W} {s d : Fin e → ℕ} {K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j))}
    (rows : ∀ j,SolvedEdge (K j)) (left : Fin e → Fin u) (right : Fin e → Fin v) (j : Fin e) : ClearingCell W :=
  ⟨Word.ofNat W j.val,(wordCells (Word.ofNat W (left j).val),wordCells (Word.ofNat W (right j).val)),
    (savedEdgeTable W (rows j)).1⟩

theorem builtClearingQueue {u v e W} {s d : Fin e → ℕ} {K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j))}
    (rows : ∀ j,SolvedEdge (K j)) (left : Fin e → Fin u) (right : Fin e → Fin v)
    (h : ℕ) (he : e ≤ h) (hs : ∀ j, s j ≤ h) :
    let cell := savedQueueCell (W:=W) rows left right
    let out := queueFromCells (List.ofFn cell)
    let order := (List.finRange e).filter (fun j => decide (0<(pricesFromLP rows).w j))
    out.1=order.map cell ∧ out.2 ≤ 1+h*(3*W+(h+1)*(W+4)+8) ∧
      ∀ j, j∈order ↔ 0<(pricesFromLP rows).w j := by
  intro cell out order
  have st (j) := savedQueueHead (rows j) W
  have build := queue_from cell (fun j => decide (0<(pricesFromLP rows).w j))
    (3*W+(h+1)*(W+4)+8) (fun j => (st j).2) (fun j => by
      dsimp only [cell,savedQueueCell]
      rw [(wordCells_spec _).2,(wordCells_spec _).2,(st j).1]
      have mono := Nat.mul_le_mul_right (W+4) (Nat.add_le_add_right (hs j) 1)
      omega) (List.finRange e)
  refine ⟨?_,?_,fun j => by simp [order]⟩
  · simpa only [out,order,List.finRange,List.map_ofFn,Function.comp_def] using build.1
  · simpa only [List.finRange,List.map_ofFn,Function.comp_def,List.length_ofFn] using
      build.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using he : (List.finRange e).length ≤ h)) 1)

def prepareClearingQueue {W} (keys : List (Word W × MatchingCost.Edge))
    (tables : List (List (StoredState W))) : List (ClearingCell W) × ℕ :=
  let queue := queueFromCells (keys.zipWith (fun k t => ⟨k.1,k.2,t⟩) tables)
  (queue.1,queue.2+keys.length*(4*W+5)+1)

def queueKeys {u v e} (W : ℕ) (left : Fin e → Fin u) (right : Fin e → Fin v) (j : Fin e) :=
  (Word.ofNat W j.val,wordCells (Word.ofNat W (left j).val),wordCells (Word.ofNat W (right j).val))

theorem prepareClearingQueue_spec {u v e W} {s d : Fin e → ℕ} {K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j))}
    (rows : ∀ j,SolvedEdge (K j)) (left : Fin e → Fin u) (right : Fin e → Fin v)
    (h : ℕ) (he : e ≤ h) (hs : ∀ j, s j ≤ h) :
    let tables := storeGraphTables (List.ofFn fun j => savedEdgeTable W (rows j))
    let q := prepareClearingQueue (List.ofFn (queueKeys W left right)) tables.1
    let order := (List.finRange e).filter (fun j => decide (0<(pricesFromLP rows).w j))
    q.1=order.map (savedQueueCell (W:=W) rows left right) ∧
    q.2 ≤ 2+h*(3*W+(h+1)*(W+4)+8)+h*(4*W+5) ∧ ∀ j, j∈order ↔ 0<(pricesFromLP rows).w j := by
  intro tables q order
  let key := queueKeys W left right
  let table := fun j => savedEdgeTable W (rows j)
  let cell := savedQueueCell (W:=W) rows left right
  have saved := (saveGraphTablesOn table (fun j => (table j).2) (fun _ => le_rfl) (List.finRange e)).1
  simp only [List.finRange,List.map_ofFn,Function.comp_def] at saved
  have zip (js : List (Fin e)) : (js.map key).zipWith (fun (k : Word W × MatchingCost.Edge) t =>
      (⟨k.1,k.2,t⟩ : ClearingCell W)) (js.map fun j => (table j).1) = js.map cell := by
    induction js with
    | nil => rfl
    | cons j js ih => simp only [List.map_cons,List.zipWith_cons_cons,ih]; rfl
  have bound := builtClearingQueue (W:=W) rows left right h he hs
  have eq := zip (List.finRange e)
  simp only [List.finRange,List.map_ofFn,Function.comp_def] at eq
  have actual : q=((queueFromCells (List.ofFn cell)).1,(queueFromCells (List.ofFn cell)).2+e*(4*W+5)+1) := by
    dsimp only [q,prepareClearingQueue]
    rw [saved,eq,List.length_ofFn]
  rw [actual]
  refine ⟨bound.1,?_,bound.2.2⟩
  have copy : e*(4*W+5) ≤ h*(4*W+5) := Nat.mul_le_mul_right _ he
  have scan := bound.2.1
  change (queueFromCells (List.ofFn cell)).2 ≤ _ at scan
  dsimp only; omega

end RestlessMatchings.NativeSolver.Binary
