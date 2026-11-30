import SolverAudit.Statements.EngineDeploy

namespace RestlessMatchings.NativeSolver.Binary
open Planning Planning.BPMRuntime Planning.BPM Prediction BiasPerturbation

/-- The channel's observation word at each edge, with an empty field at
an idle edge. Every observed state is encoded at the fixed register width. -/
noncomputable def slotFeedback {e} {s : Fin e → ℕ} (W : ℕ) (es : List (Fin e))
    (obs : Observations (fun j => Fin (s j+1)) es) : Fin e → Option (Word W) :=
  nextLabel (fun _ => none) (fun _ x => some (Word.ofNat W x.val)) es obs

def refreshInput {W} (one cap : Word W) (old : SlotInput W) (feedback : Option (Word W)) :
    SlotInput W × ℕ :=
  let fresh := advanceCappedAge one cap old.age feedback.isSome
  (⟨feedback.getD old.id,fresh.1,old.edge⟩,fresh.2+4*W+6)

def refreshInputs {W} (one cap : Word W) :
    List (SlotInput W × Option (Word W)) → List (SlotInput W) × ℕ
  | [] => ([],1)
  | (old,feedback)::xs =>
    let word := refreshInput one cap old feedback
    let rest := refreshInputs one cap xs
    (word.1::rest.1,word.2+rest.2+3)

/-- A clearing queue cell holds the designated edge and its stored state
table. After that edge is observed, the bad-state flag advances the queue.
The table is the same one used in regular matching slots. -/
def clearHead {W} (one : Word W) (edge : MatchingCost.Edge)
    (table : List (StoredState W)) (observed : Word W) : MatchingCost.Edge × Bool × ℕ :=
  let row := resolvedSlotRow one observed one edge table
  (edge,!row.1.negative,row.2+2*W+5)

end RestlessMatchings.NativeSolver.Binary
