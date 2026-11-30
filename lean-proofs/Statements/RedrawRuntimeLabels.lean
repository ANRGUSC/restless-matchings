import Statements.BPMRuntimeDeploy
import Statements.RedrawInitialization
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace RestlessMatchings.RedrawRuntime.Labels
open Planning BPM BPMRuntime Prediction MatchingCost

def copyWord : {w : ℕ} → Word w → Word w × ℕ
  | _, .nil => (.nil,1)
  | _, .cons bit rest =>
    let tail := copyWord rest
    (.cons bit tail.1,tail.2+3)

def saturateSucc {w} (age : Word w) : Word w × ℕ :=
  let inc := Word.ripple age (Word.zero w) true
  let copy := copyWord (if inc.2.1 then age else inc.1)
  (copy.1,inc.2.2+copy.2+2*w+2)

def rowLookup {α : Type} (key : Edge) : List (Edge × α) → Option α × ℕ
  | [] => (none,1)
  | (k,a)::tail =>
    let l := equalBits key.1 k.1
    let r := equalBits key.2 k.2
    if l.1 && r.1 then (some a,l.2+r.2+2)
    else let rest := rowLookup key tail; (rest.1,rest.2+l.2+r.2+2)

/-- Feedback from a padded play can contain additional states. A separate
    scan of the actual designation controls which observations enter memory. -/
def refreshOne {w} (one : Word w) (design : List (Edge × Unit)) (feedback : List (Edge × Word w))
    (old : SlotInput w) : SlotInput w × ℕ :=
  let designated := rowLookup old.edge design
  let seen := if designated.1.isSome then rowLookup old.edge feedback else (none,0)
  let id := copyWord (seen.1.getD old.id)
  let next := if seen.1.isSome then copyWord one else saturateSucc old.age
  (⟨id.1,next.1,old.edge⟩,designated.2+seen.2+id.2+next.2+old.edge.1.length+old.edge.2.length+5)

def refreshRows {w} (one : Word w) (design : List (Edge × Unit)) (feedback : List (Edge × Word w)) :
    List (SlotInput w) → List (SlotInput w) × ℕ
  | [] => ([],1)
  | old::tail =>
    let head := refreshOne one design feedback old
    let rest := refreshRows one design feedback tail
    (head.1::rest.1,head.2+rest.2+2)

def packDesign (ds : List Edge) := ds.map fun k => (k,())

def registerBound (w edges ds obs : ℕ) := 2+ds+edges*(22*w+20+(2*w+4)*(ds+obs))

noncomputable def registerPolynomial (width count : Polynomial ℕ) : Polynomial ℕ :=
  2+count+count*(22*width+20+(2*width+4)*(count+count))

variable {E : Type} {s : E → ℕ}
def observations {w : ℕ} (key : E → Edge) (code : ∀ e, Fin (s e) → Word w) :
    (M : List E) → Observations (fun e => Fin (s e)) M → List (Edge × Word w)
  | [], _ => []
  | e::es, (x,xs) => (key e,code e x)::observations key code es xs

def singletonObservation [DecidableEq E] (e : E) (x : Fin (s e)) :
    Observations (fun a => Fin (s a)) ({e} : Finset E).toList :=
  cast (congrArg (Observations (fun a => Fin (s a))) (Finset.toList_singleton e).symm) (x,())

def Represents {w} (key : E → Edge) (z : BPM.Labels (fun e => Fin (s e)))
    (input : E → SlotInput w) : Prop :=
  ∀ e, (input e).id.value=(z e).1.val ∧ (input e).age.value=min (BPM.age z e) (2^w-1) ∧
    (input e).edge=key e ∧ (key e).1.length ≤ w ∧ (key e).2.length ≤ w

/-- Includes inspecting and attaching the designation flags to each returned
    identifier, both lookup scans, copies and the fixed-width saturated update. -/
def updateLabels {w} (one : Word w) (design : List Edge) (feedback : List (Edge × Word w))
    (current : List (SlotInput w)) : List (SlotInput w) × ℕ :=
  let new := refreshRows one (packDesign design) feedback current
  (new.1,new.2+design.length+1)

end RestlessMatchings.RedrawRuntime.Labels
