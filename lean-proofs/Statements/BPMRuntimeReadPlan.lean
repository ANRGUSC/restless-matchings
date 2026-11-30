import Statements.BPMRuntimeStateRows
import Statements.BPMRuntimePass

namespace RestlessMatchings.Planning.BPMRuntime

def materializeCells {W} : List (StoredState W × ℕ) → List (StoredState W) × ℕ
  | [] => ([],1)
  | (c,charge)::xs =>
    let (rest,more) := materializeCells xs
    (c::rest,charge+more+W+4)

def wideCell {s d K} (W : ℕ) (x : @SolvedEdge s d K) (i : Fin (s+1)) : StoredState W × ℕ :=
  let (cell,work) := solvedStateRow x i
  let (t,copy) := resizeWord W cell.threshold
  (⟨cell.retained,cell.negative,t⟩,work+copy+2)

def savedEdgeTable {s d K} (W : ℕ) (x : @SolvedEdge s d K) : List (StoredState W) × ℕ :=
  materializeCells (List.ofFn (wideCell W x))

def resolvedSlotRow {w} (one id currentAge : Word w) (edge : MatchingCost.Edge)
    (table : List (StoredState w)) : SlotRow w × ℕ :=
  let (c,work) := readState one ⟨false,false,one⟩ id table
  (⟨edge,c.retained,c.negative,c.threshold,currentAge⟩,work+4*w+8)

def ReadSolvedPlan : Prop :=
  ∀ (s d : ℕ) (K : ThresholdData (Fin (s+1)) (Fin d)) (x : SolvedEdge K) (W : ℕ),
    stateWidth s x.bits ≤ W →
    let table := savedEdgeTable W x
    table.2 ≤ 1+(s+1)*(stateRowBudget s d (stateWidth s x.bits)+4*W+7) ∧
      ∀ (i : Fin (s+1)) (one id currentAge : Word W) (edge : MatchingCost.Edge),
      one.value=1 → id.value=i.val →
      let r := resolvedSlotRow one id currentAge edge table.1
      r.1.edge=edge ∧ r.1.age=currentAge ∧ r.1.retained=decide (0<(x.excess:ℝ)) ∧
      r.1.negative=decide (K.drift (fun k => (normalizedPotential x.potential k:ℝ)) i < 0) ∧
      r.1.threshold.value=x.time i ∧ r.2 ≤ 5*W+13+(s+2)*(20*W+12)

end RestlessMatchings.Planning.BPMRuntime
