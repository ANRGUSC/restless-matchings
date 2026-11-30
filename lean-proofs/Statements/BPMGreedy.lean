import Statements.BPMScheduler
import Mathlib.Data.Fintype.Prod

namespace RestlessMatchings.Planning.BPM

variable {U V E : Type} [DecidableEq U] [DecidableEq V] [DecidableEq E]

/-- Scan each candidate once. Already allocated endpoints exclude an edge. -/
def greedy (left : E → U) (right : E → V) : List E → Finset E → Finset E
  | [], M => M
  | e :: tail, M =>
    if left e ∈ M.image left ∨ right e ∈ M.image right then greedy left right tail M
    else greedy left right tail (insert e M)

def GreedyCompletionStatement : Prop :=
  ∀ {U V E : Type} [DecidableEq U] [DecidableEq V] [DecidableEq E]
    (left : E → U) (right : E → V) (eligible seed : Finset E),
    Matching left right seed → seed ⊆ eligible →
    let M := greedy left right eligible.toList seed
    seed ⊆ M ∧ MaximalMatching left right eligible M

def CompletePaddingStatement : Prop :=
  ∀ {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V],
    Fintype.card U ≤ Fintype.card V → ∀ seed : Finset (U × V),
    Matching Prod.fst Prod.snd seed →
    let M := greedy Prod.fst Prod.snd (Finset.univ : Finset (U × V)).toList seed
    seed ⊆ M ∧ Matching Prod.fst Prod.snd M ∧ ∀ u, u ∈ M.image Prod.fst

end RestlessMatchings.Planning.BPM
