import Statements.PlannerConstruction
import Statements.Clearing

namespace RestlessMatchings.Planning.BPM
open RestlessMatchings.Prediction
noncomputable section

def clearingUpdate {E : Type} [DecidableEq E] {S : E → Type}
    (z : Labels S) (e : E) (x : S e) : Labels S :=
  Function.update (aged z) e (x,0)

/-- Number of clearing slots consumed up to the horizon. The current
retained edge is sampled repeatedly until its observed state is bad.
The first sample uses the actual age, including ages greater than one. -/
def queueSlots {E : Type} [DecidableEq E] {S : E → Type} (ch : Channels E S)
    (bad : (e : E) → S e → Bool) : ℕ → List E → Labels S → ℝ
  | 0, _, _ => 0
  | _+1, [], _ => 0
  | n+1, e :: rest, z => 1 + (ch.predictive z e).mean fun x =>
      queueSlots ch bad n (if bad e x then rest else e :: rest) (clearingUpdate z e x)

/-- The entire sequential clearing prefix has uniformly bounded truncated
expectation from any initial last-observation labels, for every finite queue.
Only irreducibility of the age-one chain is needed; later activation ages
use their own earlier unsampled-slot dynamics. -/
def QueueClearingStatement : Prop :=
  ∀ {E : Type} [DecidableEq E] {S D : E → Type} [∀ e, Fintype (S e)]
    [∀ e, DecidableEq (S e)] [∀ e, Nonempty (S e)]
    (K : (e : E) → ThresholdData (S e) (D e)) (ch : Channels E S)
    (v : (e : E) → S e → ℝ), Represents K ch →
    let bad := fun e x => decide (0 ≤ (K e).drift (v e) x)
    ∃ C : E → ℝ, (∀ e, 0 ≤ C e) ∧
      ∀ T es z, queueSlots ch bad T es z ≤ (es.map C).sum

end
end RestlessMatchings.Planning.BPM
