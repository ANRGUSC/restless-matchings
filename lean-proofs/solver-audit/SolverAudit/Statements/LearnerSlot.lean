import SolverAudit.Statements.LearnerDeploy
import Statements.RedrawRuntimeLabels

namespace RestlessMatchings.NativeSolver
open Planning BPM BPMRuntime RedrawRuntime RedrawRegret MainRegret Prediction Polynomial

def WithSlotFeedback {m n W : ℕ} {s : MainRegret.Edge m n → ℕ} {p : Prices (fun e => Fin (s e+1))}
    (sched : Schedule p Prod.fst Prod.snd) (tables : List (List (StoredState W))) (budget : ℕ) : Prop :=
  ∀ (z : {z // p.Valid Prod.fst Prod.snd z}) (l : Fin m → List Bool) (r : Fin n → List Bool),
    Function.Injective l → Function.Injective r →
    let key := fun e : MainRegret.Edge m n => (l e.1,r e.2)
    ∀ input : MainRegret.Edge m n → SlotInput W, Labels.Represents key z.val input →
    let one := Word.ofNat W 1
    let order := learnerOrder m n
    let out := runPaddedSlot one (order.map input) tables
    out.1.toFinset=(sched.choose z).image key ∧ out.2.1.toFinset=(sched.pad z).image key ∧
    ∀ obs : Observations (fun e => Fin (s e+1)) (sched.choose z).toList,
    ∀ feedback : List (MatchingCost.Edge × Word W), (feedback.map Prod.fst).Nodup →
    (feedback.map Prod.fst).toFinset=out.2.1.toFinset →
    (∀ y∈Labels.observations key (fun _ i => Word.ofNat W i.val) (sched.choose z).toList obs,y∈feedback) →
    let next := Labels.updateLabels one out.1 feedback (order.map input)
    (∃ row, Labels.Represents key (after z.val (sched.choose z) obs) row ∧ next.1=order.map row) ∧
      out.2.2+next.2 ≤ budget

end RestlessMatchings.NativeSolver
