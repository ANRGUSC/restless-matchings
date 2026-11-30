import Statements.LocalOptimum
import Statements.BPMGreedy

namespace RestlessMatchings.Planning.BPM

open RestlessMatchings.Prediction
open scoped BigOperators
noncomputable section

/-- The numerical transition and reward data of the breakpoint planner
represent the channel at every positive integer prediction age. -/
structure Represents {E : Type} {S D : E → Type} [∀ e, Fintype (S e)]
    [∀ e, DecidableEq (S e)]
    (K : (e : E) → ThresholdData (S e) (D e)) (ch : Channels E S) : Prop where
  reward : ∀ e i, (K e).reward i = ch.reward e i
  row : ∀ e i n, 1 ≤ n → ∀ f, (ch.row e i n).mean f = ∑ j, plannerEntry (K e) i n j * f j

/-- All local prices and normalized potentials exist at every nonnegative
pair of endpoint prices. The time price minimizes the true all-age dual
problem, even for edges omitted by the retained scheduler. -/
def LocalRulesExistence : Prop :=
  ∀ {U V E : Type} {S D : E → Type} [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] [∀ e, Fintype (D e)]
    (K : (e : E) → ThresholdData (S e) (D e)) (ch : Channels E S)
    (left : E → U) (right : E → V) (pL : U → ℝ) (pR : V → ℝ),
    Represents K ch → (∀ u, 0 ≤ pL u) → (∀ v, 0 ≤ pR v) →
    ∃ p : Prices S, LocalRules ch p left right pL pR ∧
      ∀ e, (K e).Minimizes (pL (left e) + pR (right e)) (p.w e) ∧ ∃ i, p.v e i = 0

end
end RestlessMatchings.Planning.BPM
