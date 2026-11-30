import Statements.BPMRuntimePolicy
import Statements.MatchingCost

namespace RestlessMatchings.Planning.BPMRuntime

structure SlotRow (w : ℕ) where
  edge : MatchingCost.Edge
  retained : Bool
  negative : Bool
  threshold : Word w
  age : Word w

/-- Classify a slot's retained edges in their fixed input order. -/
def slotLists {w : ℕ} : List (SlotRow w) → List MatchingCost.Edge × List MatchingCost.Edge × ℕ
  | [] => ([],[],1)
  | row::rs =>
    let (eligible,good,cost) := slotLists rs
    let (ready,cmp) := row.age.atLeast row.threshold
    (if row.retained && (row.negative || ready) then row.edge::eligible else eligible,
      if row.retained && row.negative then row.edge::good else good, cost+cmp+8)

def slotPlan {w : ℕ} (rows : List (SlotRow w)) : List MatchingCost.Edge × ℕ :=
  let (eligible,good,classification) := slotLists rows
  let (matching,scan) := MatchingCost.scan eligible good
  (matching,classification+scan)

/-- Binary slot classification and the resulting designated matching agree
with BPM for its actual given prices and labels. Saturated ages may be used:
the cap only has to cover the threshold of the currently observed state. -/
def DesignatedSlotCost : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] {S : E → Type}
    (p : BPM.Prices S) (z : BPM.Labels S) (es : List E)
    (w cap : ℕ) (record : E → SlotRow w),
    (∀ e ∈ es, (record e).edge.1.length ≤ w ∧ (record e).edge.2.length ≤ w) →
    (∀ e ∈ es, (record e).retained = decide (0 < p.w e) ∧
      (record e).negative = decide (p.drift e (z e).1 < 0) ∧
      (record e).threshold.value = p.threshold e (z e).1 ∧
      (record e).age.value = min (BPM.age z e) cap ∧ p.threshold e (z e).1 ≤ cap) →
    let encode := fun e => (record e).edge
    let eligible := (es.filter (fun e => decide (e ∈ p.eligible z))).map encode
    let good := (es.filter (fun e => decide (e ∈ p.good z))).map encode
    let result := slotPlan (es.map record)
    result.1.toFinset = BPM.greedy Prod.fst Prod.snd eligible good.toFinset ∧
      result.2 ≤ 2+es.length*(13*w+12+(2*w+3)*(2*es.length))

end RestlessMatchings.Planning.BPMRuntime
