import Statements.RedrawRuntimePadding
import Statements.BPMRuntimeDeploy

namespace RestlessMatchings.RedrawRuntime
open Planning BPM BPMRuntime

/-- Keep designated observations and the complete assignment as distinct
outputs. Padded observations are never fed to the policy. -/
def runPaddedSlot {W} (one : Word W) (inputs : List (SlotInput W)) (tables : List (List (StoredState W))) :
    List MatchingCost.Edge × List MatchingCost.Edge × ℕ :=
  let first := deploySlot one inputs tables
  let filled := MatchingCost.scan (inputs.map SlotInput.edge) first.1
  (first.1,filled.1,first.2+filled.2+1)

def LearnerSavedSlot : Prop :=
  ∀ {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (s d : U × V → ℕ) (K : ∀ e, ThresholdData (Fin (s e+1)) (Fin (d e))) (rows : ∀ e, SolvedEdge (K e))
    (p : Prices (fun e => Fin (s e+1))) (sched : Schedule p Prod.fst Prod.snd)
    (order : List (U × V)), (∀ e, e ∈ order) → Fintype.card U ≤ Fintype.card V → PriorityGreedy order sched →
    (∀ e, p.w e = ((rows e).excess:ℝ)) →
    (∀ e i, p.drift e i = (K e).drift (fun j => (normalizedPotential (rows e).potential j:ℝ)) i) →
    (∀ e i, p.threshold e i = (rows e).time i) →
    ∀ (W H initialization : ℕ) (one : Word W), one.value=1 →
    (∀ e, stateWidth (s e) (rows e).bits ≤ W) → (∀ e, s e ≤ H) →
    (∀ e, 1+(s e+1)*(stateRowBudget (s e) (d e) (stateWidth (s e) (rows e).bits)+4*W+7) ≤ initialization) →
    let tables := storeGraphTables (order.map fun e => savedEdgeTable W (rows e))
    tables.2 ≤ 1+order.length*(initialization+3) ∧
    ∀ (z : {z // p.Valid Prod.fst Prod.snd z}) (l : U → List Bool) (r : V → List Bool),
      Function.Injective l → Function.Injective r → ∀ input : ∀ e : U × V, SlotInput W,
      (∀ e, (input e).id.value=(z.val e).1.val ∧ (input e).age.value=min (age z.val e) (2^W-1) ∧
        (input e).edge=(l e.1,r e.2) ∧ (input e).edge.1.length ≤ W ∧ (input e).edge.2.length ≤ W) →
      let out := runPaddedSlot one (order.map input) tables.1
      let key := fun e : U × V => (l e.1,r e.2)
      out.1.toFinset=(sched.choose z).image key ∧ out.2.1.toFinset=(sched.pad z).image key ∧
        out.2.2 ≤ 6+order.length*(5*W+16+(H+2)*(20*W+12)+13*W+12+
          (2*W+3)*(2*order.length)+2+(2*W+3)*(3*order.length))

end RestlessMatchings.RedrawRuntime
