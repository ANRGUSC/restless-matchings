import Statements.BPMRuntimeReadPlan
import Statements.BPMRuntimeDesignation

namespace RestlessMatchings.Planning.BPMRuntime
open BPM
open scoped BigOperators

def storeGraphTables {w} : List (List (StoredState w) × ℕ) → List (List (StoredState w)) × ℕ
  | [] => ([],1)
  | (v,c)::xs =>
    let (out,d) := storeGraphTables xs
    (v::out,c+d+3)

structure SlotInput (w : ℕ) where
  id : Word w
  age : Word w
  edge : MatchingCost.Edge

def gatherSlotRows {w} (one : Word w) :
    List (SlotInput w) → List (List (StoredState w)) → List (SlotRow w) × ℕ
  | a::as,t::ts =>
    let (r,c) := resolvedSlotRow one a.id a.age a.edge t
    let (rs,d) := gatherSlotRows one as ts
    (r::rs,c+d+3)
  | _,_ => ([],1)

def deploySlot {w} (one : Word w) (inputs : List (SlotInput w)) (tables : List (List (StoredState w))) :
    List MatchingCost.Edge × ℕ :=
  let (rs,c) := gatherSlotRows one inputs tables
  let (m,d) := slotPlan rs
  (m,c+d+1)

/-- Starting with solved LP rows, construct every state table once and execute
the actual scheduler by reading it with binary state labels and capped ages.
A simple graph identifies the selected edges by their endpoint pairs. -/
def DeploymentWithPriority (showOrder : Bool) : Prop :=
  ∀ {U V A : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Nonempty A]
    (e : ℕ) (s d : Fin e → ℕ) (K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j)))
    (ch : Channels (Fin e) (fun j => Fin (s j+1))) (left : Fin e → U) (right : Fin e → V)
    (acts : A → Finset (Fin e)) (rows : ∀ j, SolvedEdge (K j)) (pL : U → ℝ) (pR : V → ℝ),
    Represents K ch → (∀ a, Matching left right (acts a)) →
    (∀ j, ((rows j).c:ℝ) = pL (left j)+pR (right j)) → (∀ i, 0 ≤ pL i) → (∀ i, 0 ≤ pR i) →
    let p := pricesFromLP rows
    ∃ sched : Schedule p left right,
      withPriority showOrder (∀ z, sched.choose z = greedy left right
        ((List.finRange e).filter fun j => decide (j ∈ p.eligible z.val)) (p.good z.val)) <|
      (∀ ε η : ℝ, 0 ≤ ε → η ≤ ε/(4+ε) → residualNorm left right p.w pL pR ≤ η*∑ j, p.w j →
        RewardFactor ch acts p sched (3+ε)) ∧
      ∀ (W : ℕ) (one : Word W), one.value=1 → (∀ j, stateWidth (s j) (rows j).bits ≤ W) →
      let tables := storeGraphTables (List.ofFn fun j => savedEdgeTable W (rows j))
      tables.2 ≤ 1+∑ j, (1+(s j+1)*(stateRowBudget (s j) (d j) (stateWidth (s j) (rows j).bits)+4*W+7)+3) ∧
      ∀ (z : {z // p.Valid left right z}) (l : U → List Bool) (r : V → List Bool),
        Function.Injective l → Function.Injective r →
        ∀ input : Fin e → SlotInput W,
        (∀ j, (input j).id.value = (z.val j).1.val ∧ (input j).age.value = min (age z.val j) (2^W-1) ∧
          (input j).edge = (l (left j),r (right j)) ∧
          (input j).edge.1.length ≤ W ∧ (input j).edge.2.length ≤ W) →
        let out := deploySlot one (List.ofFn input) tables.1
        out.1.toFinset = (sched.choose z).image (fun j => (input j).edge) ∧
          out.2 ≤ 4+(∑ j, (5*W+16+(s j+2)*(20*W+12)))+e*(13*W+12+(2*W+3)*(2*e))

abbrev DeploySolvedPolicy := DeploymentWithPriority false

end RestlessMatchings.Planning.BPMRuntime
