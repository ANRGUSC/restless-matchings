import SolverAudit.Statements.LearnerExplore
import Statements.Implementation.RedrawRuntimeBits
import Statements.RedrawRuntimeCover
import Statements.RedrawRuntimeLabels

namespace RestlessMatchings.NativeSolver
open Polynomial Planning.BPMRuntime RedrawRuntime RedrawRegret MainRegret Prediction

abbrev CounterTape := List RedrawRuntime.Binary.CounterCell
abbrev Buffer := Option (List Bool) × CounterTape

/-- A missing observation leaves the cell alone. The first value in the
block starts its buffer. Every subsequent value increments one transition. -/
def recordFeedback (key : MatchingCost.Edge) (feedback : List (MatchingCost.Edge × List Bool))
    (old : Buffer) : Buffer × ℕ :=
  let seen := Labels.rowLookup key feedback
  match seen.1 with
  | none => (old,seen.2+2)
  | some next =>
    let update := match old.1 with
      | none => (old.2,1)
      | some prev => RedrawRuntime.Binary.observe prev next old.2
    ((some next,update.1),seen.2+update.2+next.length+4)

def blockFeedback {m n} [NeZero n] (hmn : m ≤ n) (block : Fin n)
    (s : MainRegret.Edge m n → ℕ) (state : ∀ i, Fin (s (i,Regret.channel hmn i block)+1)) :=
  (List.finRange m).map fun i => ((i.val.bits,(Regret.channel hmn i block).val.bits),(state i).val.bits)

def blockSample {m n} [NeZero n] (hmn : m ≤ n) (block : Fin n)
    (s : MainRegret.Edge m n → ℕ) (state : ∀ i, Fin (s (i,Regret.channel hmn i block)+1))
    (e : MainRegret.Edge m n) : Option (Fin (s e+1)) :=
  match e with
  | (i,j) => if h : Regret.channel hmn i block=j then some (h ▸ state i) else none

noncomputable def recorderPolynomial : Polynomial ℕ :=
  exploreSlotPolynomial+2+X^2*(3+(2*X+4)*X+X+7)

def RecordedExploration (m n S R T : ℕ) [NeZero n] (hmn : m ≤ n) (ρ p₀ : ℚ) : Prop :=
  ExplorationAt m n S R T hmn ρ p₀ ∧
  ∀ (block : Fin n) (s : MainRegret.Edge m n → ℕ), (∀ e, s e+1 ≤ S) →
  ∀ (state : ∀ i, Fin (s (i,Regret.channel hmn i block)+1))
    (old : ∀ e, Option (Fin (s e+1))) (c : ∀ e, Fin (s e+1) → Fin (s e+1) → ℕ),
    (∀ e i j, c e i j ≤ (executableCover n T).1) →
    let x := learnerInputSize m n S R T ρ p₀
    let output := assignmentWords (Word.ofNat (x+2) n) (Word.ofNat (x+2) block.val)
      ((List.finRange m).map fun j => Word.ofNat (x+2) j.val)
    let feedback := blockFeedback hmn block s state
    let seen := blockSample hmn block s state
    let pair := fun e => (old e).bind fun i => (seen e).map fun j => (i,j)
    let result := fun e : MainRegret.Edge m n => recordFeedback (e.1.val.bits,e.2.val.bits) feedback
      ((old e).map (fun j => j.val.bits),RedrawRuntime.Binary.countTable (c e))
    output.1.map Word.value=(List.finRange m).map (fun i => (Regret.channel hmn i block).val) ∧
    (∀ e, (result e).1.1=((seen e).or (old e)).map (fun j => j.val.bits) ∧
      (result e).1.2=RedrawRuntime.Binary.countTable (fun i j => c e i j+if pair e=some (i,j) then 1 else 0)) ∧
    output.2+1+(∑ e, ((result e).2+3)) ≤ recorderPolynomial.eval x

end RestlessMatchings.NativeSolver
