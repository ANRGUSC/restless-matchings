import Statements.RedrawRuntimePricing
import Statements.BPMRuntimeExactPlan

namespace RestlessMatchings.RedrawRuntime
open scoped BigOperators

def leftIndex (m n : ℕ) (e : Fin (m*n)) := ((edgeNumber m n).symm e).1
def rightIndex (m n : ℕ) (e : Fin (m*n)) := ((edgeNumber m n).symm e).2

def observedMask (m n : ℕ) (i : Fin (m+n)) (e : Fin (m*n)) : Bool :=
  Fin.addCases (fun x => decide (leftIndex m n e=x)) (fun y => decide (rightIndex m n e=y)) i

/-- The graph runtime's row masks enumerate exactly the learner's
complete bipartite graph, with the same maximum degree n used in
the rounded iteration underlying its regret proof. -/
def LearnerIncidence : Prop :=
  ∀ (m n : ℕ), m ≤ n →
    let mat := Planning.BPMRuntime.graphIncidence (leftIndex m n) (rightIndex m n)
    (∀ i e, (mat i e : ℚ) = graphIncidence m n i e) ∧
    (∀ i e, (mat i e : ℚ) = if observedMask m n i e then 1 else 0) ∧
    (∀ i, (∑ e, if observedMask m n i e then (1:ℚ) else 0) ≤ n)

end RestlessMatchings.RedrawRuntime
