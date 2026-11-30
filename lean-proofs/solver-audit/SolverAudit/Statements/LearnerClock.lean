import SolverAudit.Statements.LearnerExplore
import Statements.Implementation.RedrawRuntimeBits
import Statements.RedrawRuntimeCover

namespace RestlessMatchings.NativeSolver
open RedrawRuntime RedrawRegret Polynomial Planning.BPMRuntime

inductive Phase where
  | finished | fitted | observe
  deriving DecidableEq

structure CoverCursor (w : ℕ) where
  time : Word w
  block : Word w
  sample : Word w

/-- Test the horizon first. On an exploration slot advance a single block
counter only after its last sampled state. -/
def tickCover {w} (T n q one : Word w) (c : CoverCursor w) : Phase × CoverCursor w × ℕ :=
  let stop := c.time.atLeast T
  let ready := c.block.atLeast n
  if stop.1 then (.finished,c,stop.2+2)
  else if ready.1 then (.fitted,c,stop.2+ready.2+3)
  else
    let last := c.sample.atLeast q
    let time := c.time.plus one
    let next := if last.1 then
      let v := c.block.plus one
      (CoverCursor.mk time.1 v.1 (Word.zero w),v.2+w+1)
    else
      let v := c.sample.plus one
      (CoverCursor.mk time.1 c.block v.1,v.2+w+1)
    (.observe,next.1,stop.2+ready.2+last.2+time.2+next.2+3*w+6)

noncomputable def cursorPolynomial : Polynomial ℕ := 100*(X+2)+50

def CoverControl (m n S R T : ℕ) [NeZero n] (ρ p₀ : ℚ) : Prop :=
  let x := learnerInputSize m n S R T ρ p₀
  let w := x+2
  let q := (executableCover n T).1
  ∀ (t b k : ℕ), t≤T → b≤n → k≤q → t=b*(q+1)+k →
    let c := CoverCursor.mk (Word.ofNat w t) (Word.ofNat w b) (Word.ofNat w k)
    let next := tickCover (Word.ofNat w T) (Word.ofNat w n) (Word.ofNat w q) (Word.ofNat w 1) c
    next.1=(if t=T then .finished else if b=n then .fitted else .observe) ∧
      (next.1=.observe → next.2.1.time.value=t+1 ∧ next.2.1.block.value=(if k=q then b+1 else b) ∧
        next.2.1.sample.value=(if k=q then 0 else k+1) ∧
        t+1=next.2.1.block.value*(q+1)+next.2.1.sample.value) ∧
      next.2.2 ≤ cursorPolynomial.eval x

end RestlessMatchings.NativeSolver
