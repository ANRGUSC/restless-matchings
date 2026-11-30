import Statements.Thresholds

namespace RestlessMatchings.Planning

/-- Attainment of the local dual minimum for every nonnegative activation
price, including at the boundary where the optimal time price vanishes. -/
def LocalOptimumStatement : Prop :=
  ∀ {S D : Type} [Fintype S] [Nonempty S] (K : ThresholdData S D)
    (c : ℝ), 0 ≤ c → RestlessMatchings.Prediction.UnitTest K.reward →
    ∃ w, K.Minimizes c w

end RestlessMatchings.Planning
