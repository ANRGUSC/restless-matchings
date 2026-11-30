import SolverAudit.Statements.EngineDeploy
import SolverAudit.Statements.LearnerGraph
import Statements.RedrawRuntimeSavedSlot

namespace RestlessMatchings.NativeSolver
open OAI.Optimization.LinearProgramming.RAM
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Planning BPM BPMRuntime

def numberedTables {m n W} {s : Edge m n → ℕ} {D} {K : ∀ e, ThresholdData (Fin (s e+1)) (Fin D)}
    (rows : ∀ e, SolvedEdge (K e)) :=
  storeGraphTables ((learnerOrder m n).map (fun e => savedEdgeTable W (rows e)))

def PaddedSlotImplements {m n W : ℕ} {s : Edge m n → ℕ} {p : Prices (fun e => Fin (s e+1))}
    (sched : Schedule p Prod.fst Prod.snd) (tables : List (List (StoredState W))) (budget : ℕ) : Prop :=
  ∀ (z : {z // p.Valid Prod.fst Prod.snd z}) (l : Fin m → List Bool) (r : Fin n → List Bool),
    Function.Injective l → Function.Injective r → ∀ input : Edge m n → SlotInput W,
    (∀ e, (input e).id.value=(z.val e).1.val ∧ (input e).age.value=min (age z.val e) (2^W-1) ∧
      (input e).edge=(l e.1,r e.2) ∧ (input e).edge.1.length ≤ W ∧ (input e).edge.2.length ≤ W) →
    let out := runPaddedSlot (Word.ofNat W 1) ((learnerOrder m n).map input) tables
    let key := fun e : Edge m n => (l e.1,r e.2)
    out.1.toFinset=(sched.choose z).image key ∧ out.2.1.toFinset=(sched.pad z).image key ∧ out.2.2 ≤ budget

end RestlessMatchings.NativeSolver
