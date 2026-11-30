import Statements.BPMRuntimeLabelAccess
import Statements.BPMRuntimeReward
import Statements.BPMRuntimeFlags

namespace RestlessMatchings.Planning.BPMRuntime

def stateWidth (s b : ℕ) := (s+1)*(3*b+2)+5*b+4

def stateRowBudget (s d w : ℕ) :=
  12+2*(s+1)*(10*wordPrimitiveBudget w+1)+2*wordPrimitiveBudget w+
    d*(17*wordPrimitiveBudget w+14*w+9)+w

/-- Read the canonical binary input fields for a solved edge. Save both
flags and the least tight age for use in subsequent scheduling slots. -/
def solvedStateRow {s d K} (x : @SolvedEdge s d K) (i : Fin (s+1)) :
    StoredState (stateWidth s x.bits) × ℕ :=
  let w := stateWidth s x.bits
  let enc := encodeFraction w
  let rat := fun q => enc (Fraction.ofRat q)
  let f := stateFlags (enc (Fraction.ofNat 0)) (rat (x.potential i)) (rat x.excess)
    (Word.ofNat w (2^(w-1))) (List.ofFn fun j => ⟨rat (x.model.weight i j),rat (x.potential j)⟩)
  let one := Word.ofNat w 1
  if f.1 then
    let (t,c) := extractWord x.bits x.model x.c x.excess x.potential i
    (⟨f.1,f.2.1,t.getD one⟩,f.2.2+c+w+3)
  else (⟨false,f.2.1,one⟩,f.2.2+w+3)

def SolvedStateRows : Prop :=
  ∀ (s d : ℕ) (K : ThresholdData (Fin (s+1)) (Fin d)) (x : SolvedEdge K) (i : Fin (s+1)),
    let out := solvedStateRow x i
    out.1.retained = decide (0<(x.excess:ℝ)) ∧
    out.1.negative = decide (K.drift (fun k => (normalizedPotential x.potential k:ℝ)) i < 0) ∧
    out.1.threshold.value = x.time i ∧
    out.2 ≤ stateRowBudget s d (stateWidth s x.bits)

end RestlessMatchings.Planning.BPMRuntime
