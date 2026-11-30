import Statements.CorrectedBPM

namespace RestlessMatchings.Planning.BPM
open Prediction Filter

/-- Whole-run factor for a specified initial clearing order, including
admissible physical completions and the original history-dependent oracle. -/
def RewardFromQueue {U V E A : Type} [Fintype E] [DecidableEq E] {S : E → Type}
    {left : E → U} {right : E → V} (ch : Channels E S) (actions : A → Finset E) (p : Prices S)
    (sched : Schedule p left right) (factor : ℝ) (queue : List E) : Prop :=
  ∀ (z : Labels S) (X : Type) (actual : Model X Unit) (project : X → List E × Labels S),
    AdmissibleCompletion (designatedModel ch sched) actual project →
    ∀ x, (project x).1=queue →
      limsup (fun n : ℕ => horizonOracle (ch.model actions) n z / n) atTop / factor ≤
      liminf (fun n : ℕ => blockReward actual (fun _ => ()) n x / n) atTop

end RestlessMatchings.Planning.BPM
