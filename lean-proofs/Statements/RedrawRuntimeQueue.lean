import Statements.RedrawInitialization
import Statements.MatchingCost

namespace RestlessMatchings.RedrawRuntime
open RedrawRegret MainRegret

structure QueueCell where
  edge : MatchingCost.Edge
  pending : Bool

def queueHead : List QueueCell → Option MatchingCost.Edge × ℕ
  | [] => (none,1)
  | c::cs =>
    let width := c.edge.1.length+c.edge.2.length+2
    if c.pending then (some c.edge,width) else let rest := queueHead cs; (rest.1,rest.2+width)

/-- A single returned feedback flag suffices to keep or clear one edge.
Both keys are compared and every updated bit is copied. -/
def updateQueue (edge : MatchingCost.Edge) (clear : Bool) : List QueueCell → List QueueCell × ℕ
  | [] => ([],1)
  | c::cs =>
    let left := MatchingCost.equalBits edge.1 c.edge.1
    let right := MatchingCost.equalBits edge.2 c.edge.2
    let rest := updateQueue edge clear cs
    (⟨c.edge,c.pending && !(clear && left.1 && right.1)⟩::rest.1,
      left.2+right.2+rest.2+c.edge.1.length+c.edge.2.length+6)

def QueueWordExecution : Prop :=
  ∀ m n : ℕ, [NeZero m] → [NeZero n] → ∀ {S : Edge m n → Type} {p : Planning.BPM.Prices S}
    (y : InitState p) (w : ℕ) (key : Edge m n → MatchingCost.Edge), Function.Injective key →
    (∀ e, (key e).1.length ≤ w ∧ (key e).2.length ≤ w) →
    let table := (queueOrder m n).map (fun e => QueueCell.mk (key e) (decide (e ∈ y.todo)))
    (0 < y.todo.card → (queueHead table).1 = some (key (firstRemaining y))) ∧
    (queueHead table).2 ≤ 1+m*n*(2*w+2) ∧
    ∀ (e : Edge m n) (he : e ∈ y.todo) (x : S e) (clear : Bool),
      clear = decide (0 ≤ p.drift e x) →
      let out := updateQueue (key e) clear table
      out.1 = (queueOrder m n).map (fun j => QueueCell.mk (key j) (decide (j ∈ (stepInit y e he x).todo))) ∧
        out.2 ≤ 1+m*n*(4*w+8)

end RestlessMatchings.RedrawRuntime
