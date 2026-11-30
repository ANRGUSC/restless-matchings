import SolverAudit.Statements.LearnerClock
import SolverAudit.Statements.LearnerRecorder

namespace RestlessMatchings.NativeSolver
open RedrawRuntime RedrawRegret Planning.BPMRuntime MainRegret Polynomial

noncomputable def explorationDecisionCost := cursorPolynomial+recorderPolynomial

/-- On a live exploration slot, the block number read by the cursor
selects the assignment and the precise returned states written to memory. -/
def RunningExploration (m n S R T : ℕ) [NeZero n] (hmn : m ≤ n) (ρ p₀ : ℚ) : Prop :=
  let x := learnerInputSize m n S R T ρ p₀
  let w := x+2
  let q := (executableCover n T).1
  CoverControl m n S R T ρ p₀ ∧ RecordedExploration m n S R T hmn ρ p₀ ∧
    ∀ (t : ℕ) (block : Fin n) (k : ℕ), t<T → k≤q → t=block.val*(q+1)+k →
    let cursor := CoverCursor.mk (Word.ofNat w t) (Word.ofNat w block.val) (Word.ofNat w k)
    let tick := tickCover (Word.ofNat w T) (Word.ofNat w n) (Word.ofNat w q) (Word.ofNat w 1) cursor
    let assigned := assignmentWords (Word.ofNat w n) cursor.block ((List.finRange m).map fun j => Word.ofNat w j.val)
    tick.1=.observe ∧ assigned.1.map Word.value=(List.finRange m).map (fun i => (Regret.channel hmn i block).val) ∧
    ∀ (s : MainRegret.Edge m n → ℕ), (∀ e, s e+1 ≤ S) →
    ∀ (state : ∀ i, Fin (s (i,Regret.channel hmn i block)+1))
      (old : ∀ e, Option (Fin (s e+1))) (c : ∀ e, Fin (s e+1) → Fin (s e+1) → ℕ),
      (∀ e i j, c e i j ≤ q) →
      let input := blockFeedback hmn block s state
      let update := fun e : MainRegret.Edge m n => recordFeedback (e.1.val.bits,e.2.val.bits) input
        ((old e).map (fun j => j.val.bits),RedrawRuntime.Binary.countTable (c e))
      tick.2.2+(assigned.2+1+∑ e, ((update e).2+3)) ≤ explorationDecisionCost.eval x

end RestlessMatchings.NativeSolver
