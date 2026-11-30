import Statements.ExcessValue
import Statements.PlannerConstruction

namespace RestlessMatchings.Planning.BPM
open LocalPlanner
noncomputable section

/-- The finite endpoint occupation LP and the all-age price LP agree
for each represented stochastic edge. The primal maximum is attained. -/
def OccupationPriceEquality : Prop :=
  ∀ {E : Type} {S D : E → Type} [∀ e, Fintype (S e)] [∀ e, DecidableEq (S e)]
    [∀ e, Nonempty (S e)] [∀ e, Fintype (D e)]
    (K : (e : E) → ThresholdData (S e) (D e)) (ch : Channels E S),
    Represents K ch → ∀ (e : E) (c w : ℝ), 0 ≤ c → (K e).Minimizes c w →
      let P := fun i t j => plannerEntry (K e) i ((K e).age t) j
      excessValue (K e).age P (K e).reward c = w ∧
      ∃ x : Occupation (K e).age P, rewardRate (K e).reward x - c*playMass x = w

end
end RestlessMatchings.Planning.BPM
