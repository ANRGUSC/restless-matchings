import SolverAudit.Statements.BPMSlotRegisters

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

def savedQueueCell {u v e W} {s d : Fin e → ℕ} {K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j))}
    (rows : ∀ j,SolvedEdge (K j)) (left : Fin e → Fin u) (right : Fin e → Fin v) (j : Fin e) : ClearingCell W :=
  ⟨Word.ofNat W j.val,(wordCells (Word.ofNat W (left j).val),wordCells (Word.ofNat W (right j).val)),
    (savedEdgeTable W (rows j)).1⟩

def prepareClearingQueue {W} (keys : List (Word W × MatchingCost.Edge))
    (tables : List (List (StoredState W))) : List (ClearingCell W) × ℕ :=
  let queue := queueFromCells (keys.zipWith (fun k t => ⟨k.1,k.2,t⟩) tables)
  (queue.1,queue.2+keys.length*(4*W+5)+1)

def queueKeys {u v e} (W : ℕ) (left : Fin e → Fin u) (right : Fin e → Fin v) (j : Fin e) :=
  (Word.ofNat W j.val,wordCells (Word.ofNat W (left j).val),wordCells (Word.ofNat W (right j).val))

end RestlessMatchings.NativeSolver.Binary
