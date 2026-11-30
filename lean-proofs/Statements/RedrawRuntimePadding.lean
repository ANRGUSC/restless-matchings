import Statements.BPMRuntimeSlot
import Statements.GreedyFactor

namespace RestlessMatchings.RedrawRuntime
open Planning BPM BPMRuntime

/-- Both stages scan the same explicit edge order. Only the first stage
designates edges for feedback. -/
def PriorityGreedy {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {S : U × V → Type} {p : Prices S} (order : List (U × V)) (s : Schedule p Prod.fst Prod.snd) : Prop :=
  ∀ z, s.choose z = greedy Prod.fst Prod.snd (order.filter (fun e => decide (e ∈ p.eligible z.val))) (p.good z.val) ∧
    s.pad z = greedy Prod.fst Prod.snd order (s.choose z) ∧ ∀ u, u ∈ (s.pad z).image Prod.fst

def PaddedPriorityExecution : Prop :=
  ∀ {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {S : U × V → Type} (p : Prices S) (order : List (U × V)),
    (∀ e, e ∈ order) → Fintype.card U ≤ Fintype.card V →
    ∃ sched : Schedule p Prod.fst Prod.snd, PriorityGreedy order sched ∧
      ∀ z w (left : U → List Bool) (right : V → List Bool),
      Function.Injective left → Function.Injective right →
      (∀ e ∈ order, (left e.1).length ≤ w ∧ (right e.2).length ≤ w) →
      let key := fun e : U × V => (left e.1,right e.2)
      ∀ designated : List MatchingCost.Edge, designated.toFinset = (sched.choose z).image key →
      designated.length ≤ 2*order.length →
      let out := MatchingCost.scan (order.map key) designated
      out.1.toFinset = (sched.pad z).image key ∧
        out.2 ≤ 1+order.length*(2+(2*w+3)*(3*order.length))

end RestlessMatchings.RedrawRuntime
