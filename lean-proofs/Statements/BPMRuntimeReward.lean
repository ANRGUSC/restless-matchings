import Statements.BPMRuntimeExtraction
import Statements.CorrectedBPM

namespace RestlessMatchings.Planning.BPMRuntime
open BPM
open scoped BigOperators

/-- Data returned by the local LP, with its input encoding, ordinary LP
optimality/feasibility, and the width of the represented integers. -/
structure SolvedEdge {s d : ℕ} (K : ThresholdData (Fin (s+1)) (Fin d)) where
  model : LocalLP.Input (Fin (s+1)) (Fin d)
  c : ℚ
  excess : ℚ
  potential : Fin (s+1) → ℚ
  bits : ℕ
  age : K.age = model.age
  rewards : ∀ i, K.reward i = (model.reward i : ℝ)
  factors : ∀ i t, K.factor i (K.age t) = (model.switch i t : ℝ)
  weights : ∀ i j, K.weight i j = (model.weight i j : ℝ)
  optimal : K.Minimizes c excess
  feasible : LocalLP.LPFeasible model c excess (fun i => (potential i : ℝ))
  cBits : (Fraction.ofRat c).Fits bits
  excessBits : (Fraction.ofRat excess).Fits bits
  rewardBits : ∀ i, (Fraction.ofRat (model.reward i)).Fits bits
  weightBits : ∀ i j, (Fraction.ofRat (model.weight i j)).Fits bits
  potentialBits : ∀ i, (Fraction.ofRat (potential i)).Fits bits
  endpointBits : ∀ i t, (Fraction.ofRat (model.switch i t)).Fits bits ∧ model.age t ≤ 2^bits

def SolvedEdge.time {s d K} (x : @SolvedEdge s d K) (i : Fin (s+1)) : ℕ :=
  if 0 < x.excess then
    ((extractWord x.bits x.model x.c x.excess x.potential i).1.map Word.value).getD 1
  else 1

noncomputable def pricesFromLP {E : Type} {s d : E → ℕ}
    {K : ∀ e, ThresholdData (Fin (s e+1)) (Fin (d e))} (rows : ∀ e, SolvedEdge (K e)) :
    Prices (fun e => Fin (s e+1)) :=
  let v := fun e i => (normalizedPotential (rows e).potential i : ℝ)
  ⟨fun e => (rows e).excess,v,fun e => (K e).drift (v e),fun e => (K e).factor,fun e => (rows e).time⟩

/-- The schedule in the corrected reward guarantee uses the exact supplied
LP solutions, with each retained threshold actually computed from them. -/
def ScheduleFromLocalLPs : Prop :=
  ∀ {U V E A : Type} [Fintype U] [Fintype V] [Fintype E] [DecidableEq E]
    [DecidableEq U] [DecidableEq V] [Nonempty A] {s d : E → ℕ}
    (K : ∀ e, ThresholdData (Fin (s e+1)) (Fin (d e)))
    (ch : Channels E (fun e => Fin (s e+1))) (left : E → U) (right : E → V)
    (acts : A → Finset E) (rows : ∀ e, SolvedEdge (K e)) (pL : U → ℝ) (pR : V → ℝ)
    (order : List E), (∀ e, e ∈ order) →
    Represents K ch → (∀ a, Matching left right (acts a)) →
    (∀ e, ((rows e).c : ℝ) = pL (left e)+pR (right e)) →
    (∀ u, 0 ≤ pL u) → (∀ v, 0 ≤ pR v) →
    let p := pricesFromLP rows
    LocalRules ch p left right pL pR ∧
      ∃ scheduler : Schedule p left right,
        (∀ z, scheduler.choose z = greedy left right
          (order.filter fun e => decide (e ∈ p.eligible z.val)) (p.good z.val)) ∧
        AdmissibleCompletion (designatedModel ch scheduler) (designatedModel ch scheduler) id ∧
        ∀ ε η : ℝ, 0 ≤ ε → η ≤ ε/(4+ε) →
          residualNorm left right p.w pL pR ≤ η * ∑ e, p.w e →
          RewardFactor ch acts p scheduler (3+ε)

end RestlessMatchings.Planning.BPMRuntime
