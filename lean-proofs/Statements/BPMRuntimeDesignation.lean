import Statements.BPMRuntimeReward
import Statements.BPMRuntimeSlot

namespace RestlessMatchings.Planning.BPMRuntime
open BPM
open scoped BigOperators

/-- Keep the designated priority order visible when a caller will add
another scheduling pass, as in the learned full-assignment policy. -/
def withPriority (showOrder : Bool) (orderFact result : Prop) : Prop :=
  if showOrder then orderFact ∧ result else result

theorem withPriority_intro (showOrder : Bool) {orderFact result : Prop}
    (order : orderFact) (h : result) : withPriority showOrder orderFact result := by
  cases showOrder with
  | false => exact h
  | true => exact ⟨order,h⟩

/-- The binary slot implementation and the reward conclusion concern a
single scheduler and a common fixed edge order. Endpoint names are
consistent binary encodings of the graph's actual vertices. -/
def CostedDesignationWithPriority (showOrder : Bool) : Prop :=
  ∀ {U V E A : Type} [Fintype U] [Fintype V] [Fintype E] [DecidableEq E]
    [DecidableEq U] [DecidableEq V] [Nonempty A] {s d : E → ℕ}
    (K : ∀ e, ThresholdData (Fin (s e+1)) (Fin (d e)))
    (ch : Channels E (fun e => Fin (s e+1))) (left : E → U) (right : E → V)
    (acts : A → Finset E) (rows : ∀ e, SolvedEdge (K e)) (pL : U → ℝ) (pR : V → ℝ)
    (order : List E), (∀ e, e ∈ order) → Represents K ch → (∀ a, Matching left right (acts a)) →
    (∀ e, ((rows e).c : ℝ) = pL (left e)+pR (right e)) →
    (∀ u, 0 ≤ pL u) → (∀ v, 0 ≤ pR v) →
    let p := pricesFromLP rows
    ∃ scheduler : Schedule p left right,
      withPriority showOrder (∀ z, scheduler.choose z = greedy left right
        (order.filter fun e => decide (e ∈ p.eligible z.val)) (p.good z.val)) <|
      (∀ ε η : ℝ, 0 ≤ ε → η ≤ ε/(4+ε) → residualNorm left right p.w pL pR ≤ η * ∑ e, p.w e →
        RewardFactor ch acts p scheduler (3+ε)) ∧
      ∀ (z : {z // p.Valid left right z}) (w cap : ℕ) (record : E → SlotRow w)
        (l : U → List Bool) (r : V → List Bool), Function.Injective l → Function.Injective r →
        (∀ e, (record e).edge = (l (left e),r (right e))) →
        (∀ e ∈ order, (record e).edge.1.length ≤ w ∧ (record e).edge.2.length ≤ w) →
        (∀ e ∈ order, (record e).retained = decide (0 < p.w e) ∧
          (record e).negative = decide (p.drift e (z.val e).1 < 0) ∧
          (record e).threshold.value = p.threshold e (z.val e).1 ∧
          (record e).age.value = min (age z.val e) cap ∧ p.threshold e (z.val e).1 ≤ cap) →
        let result := slotPlan (order.map record)
        result.1.toFinset = (scheduler.choose z).image (fun e => (record e).edge) ∧
          result.2 ≤ 2+order.length*(13*w+12+(2*w+3)*(2*order.length))

abbrev CostedBPMDesignation := CostedDesignationWithPriority false

end RestlessMatchings.Planning.BPMRuntime
