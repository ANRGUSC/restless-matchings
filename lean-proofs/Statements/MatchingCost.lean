import Statements.BPMGreedy

namespace RestlessMatchings.MatchingCost

/-- Endpoint identifiers given as binary strings. An input uses a consistent
encoding of each vertex throughout the graph. -/
abbrev Edge := List Bool × List Bool

/-- Count bit comparisons and list-end inspections, including the final test. -/
def equalBits : List Bool → List Bool → Bool × ℕ
  | [], [] => (true,1)
  | [], _::_ | _::_, [] => (false,1)
  | a::as, b::bs =>
    if a = b then
      let (same,cost) := equalBits as bs
      (same,cost+1)
    else (false,1)

/-- Compare a candidate's endpoints with the already allocated edges. -/
def occupied (e : Edge) : List Edge → Bool × ℕ
  | [] => (false,1)
  | s::ss =>
    let (l,lc) := equalBits e.1 s.1
    let (r,rc) := equalBits e.2 s.2
    if l || r then (true,lc+rc+1)
    else
      let (found,rest) := occupied e ss
      (found,lc+rc+1+rest)

def scan : List Edge → List Edge → List Edge × ℕ
  | [], seed => (seed,1)
  | e::es, seed =>
    let (blocked,test) := occupied e seed
    let (matching,rest) := scan es (if blocked then seed else e::seed)
    (matching,test+1+rest)

/-- For a width-w encoded candidate list, the counted scan computes exactly
the greedy designation used by BPM. Its primitive comparison/scan budget
is polynomial even with a sequential list of occupied endpoints. -/
def ScanCost : Prop :=
  ∀ (candidates seed : List Edge) (w : ℕ),
    (∀ e ∈ candidates, e.1.length ≤ w ∧ e.2.length ≤ w) →
    (scan candidates seed).1.toFinset =
      Planning.BPM.greedy Prod.fst Prod.snd candidates seed.toFinset ∧
    (scan candidates seed).2 ≤ 1 + candidates.length *
      (2 + (2*w+3)*(seed.length+candidates.length))

end RestlessMatchings.MatchingCost
