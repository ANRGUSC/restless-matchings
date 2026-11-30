import Statements.BPMRuntimeSlot

namespace RestlessMatchings.Planning.BPMRuntime

structure StoredState (w : ℕ) where
  retained : Bool
  negative : Bool
  threshold : Word w

/-- Read a state table sequentially, decrementing its binary index.
The returned row charge includes copying its threshold and two flags. -/
def readState {w} (one : Word w) (fallback : StoredState w) :
    Word w → List (StoredState w) → StoredState w × ℕ
  | _,[] => (fallback,w+4)
  | index,cell::cells =>
    let (atZero,c) := index.isZero
    if atZero then (cell,c+w+5) else
      let (prev,d) := index.minus one
      let (res,z) := readState one fallback prev cells
      (res,c+d+z+2)

/-- A fresh observation sets age to one. Idle edges increment up to
the cap, so the cost and representation are independent of elapsed time. -/
def advanceCappedAge {w} (one cap old : Word w) (observed : Bool) : Word w × ℕ :=
  if observed then (one,w+2) else
    let (full,c) := old.atLeast cap
    if full then (cap,c+w+3) else
      let (next,d) := old.plus one
      (next,c+d+w+3)

def LabelAccessCost : Prop :=
  ∀ (w : ℕ) (one cap : Word w), one.value=1 → 0 < cap.value →
    (∀ (states : List (StoredState w)) (fallback : StoredState w) (id : Word w),
      (readState one fallback id states).1 = states.getD id.value fallback ∧
        (readState one fallback id states).2 ≤ w+5+(states.length+1)*(20*w+12)) ∧
    (∀ (observed : Bool) (old : Word w) (trueAge : ℕ), old.value = min trueAge cap.value →
      let next := advanceCappedAge one cap old observed
      next.1.value = min (if observed then 1 else trueAge+1) cap.value ∧ next.2 ≤ 24*w+10)

end RestlessMatchings.Planning.BPMRuntime
