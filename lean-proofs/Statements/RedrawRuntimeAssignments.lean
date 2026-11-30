import Statements.RedrawInitialization
import Statements.BPMRuntimePolicy

namespace RestlessMatchings.RedrawRuntime
open Planning.BPMRuntime RedrawRegret MainRegret

/-- For inputs below twice the modulus, one subtraction is sufficient. -/
def cyclicWord {w} (a b n : Word w) : Word w × ℕ :=
  let sum := a.plus b
  let cmp := sum.1.atLeast n
  if cmp.1 then let diff := sum.1.minus n; (diff.1,sum.2+cmp.2+diff.2+1)
  else (sum.1,sum.2+cmp.2+1)

def clearingBlock {w} (n i j : Word w) : Word w × ℕ :=
  let diff := n.minus i
  let out := cyclicWord diff.1 j n
  (out.1,diff.2+out.2+1)

def assignmentWords {w} (n block : Word w) : List (Word w) → List (Word w) × ℕ
  | [] => ([],1)
  | u::us =>
    let out := cyclicWord u block n
    let rest := assignmentWords n block us
    (out.1::rest.1,out.2+rest.2+w+1)

/-- The identical assignment kernel serves the cyclic exploration cover
and, at its computed block, the designated edge during clearing. -/
def AssignmentWordExecution : Prop :=
  ∀ m n : ℕ, [NeZero n] → ∀ (hmn : m ≤ n) (w : ℕ),
    2*n < 2^w → ∀ (N : Word w) (ix : Fin m → Word w), N.value=n → (∀ i, (ix i).value=i.val) →
    (∀ (block : Fin n) (b : Word w), b.value=block.val →
      let out := assignmentWords N b ((List.finRange m).map ix)
      out.1.map Word.value = (List.finRange m).map (fun i => (Regret.channel hmn i block).val) ∧
      out.2 ≤ 1+m*(37*w+8)) ∧
    ∀ (e : Edge m n) (j : Word w), j.value=e.2.val →
      let block := clearingBlock N (ix e.1) j
      let out := assignmentWords N block.1 ((List.finRange m).map ix)
      block.1.value=(coverIndex hmn e).val ∧
      out.1.map Word.value = (List.finRange m).map (fun i => (coveringAssignment hmn e i).val) ∧
      block.2+out.2 ≤ 49*w+9+(1+m*(37*w+8))

end RestlessMatchings.RedrawRuntime
