import SolverAudit.Statements.BPMQueue
import SolverAudit.Statements.LearnerInstalled
import Statements.RedrawRuntimeQueue

namespace RestlessMatchings.NativeSolver
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Planning BPM BPMRuntime

abbrev QueueTables (W : ℕ) := List (MatchingCost.Edge × List (StoredState W))

def installedQueueTables {W} (keys : List MatchingCost.Edge) (tables : List (List (StoredState W))) : QueueTables W :=
  keys.zip tables

/-- Scan the saved models and store the positive-excess bit alongside
each key. The charge includes writing the keyed copy of the tables. -/
def installedQueueStart {W} : QueueTables W → List QueueCell × ℕ
  | [] => ([],1)
  | (key,states)::tail =>
    let result := installedQueueStart tail
    (⟨key,(states.head?.map StoredState.retained).getD false⟩::result.1,
      result.2+2*key.1.length+2*key.2.length+states.length*(W+4)+8)

def installedQueueAttempt {W} (one : Word W) (tables : QueueTables W) (pending : List QueueCell) (sample : Word W) :
    Option (MatchingCost.Edge × Bool) × List QueueCell × ℕ :=
  let head := queueHead pending
  match head.1 with
  | none => (none,pending,head.2+1)
  | some key =>
    let found := RedrawRuntime.Labels.rowLookup key tables
    let flag := Binary.clearHead one key (found.1.getD []) sample
    let next := updateQueue key flag.2.1 pending
    (some (key,flag.2.1),next.1,head.2+found.2+flag.2.2+next.2+4)

def queueFlags {m n} {S : Edge m n → Type} {p : Prices S} (key : Edge m n → MatchingCost.Edge)
    (y : InitState p) := (queueOrder m n).map fun e => QueueCell.mk (key e) (decide (e∈y.todo))

variable {m n D T : ℕ} [NeZero m] [NeZero n] {g : Binary.Engine} {calls : g.Calls} {s : Edge m n → ℕ} {ρ p₀ : ℚ}
  {fit : ∀ e, Fit (Fin (s e+1)) ρ p₀} {r : ∀ e, Fin (s e+1) → ℚ} {hr : ∀ e, UnitTest (fun i => (r e i:ℝ))}
  {plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e))} {b B : ℕ}

end RestlessMatchings.NativeSolver
