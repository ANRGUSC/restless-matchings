import Statements.BPMCertificate
import Statements.CCM

namespace RestlessMatchings.Planning

/-- Finite-horizon Bellman values are the maximum among arbitrary randomized
policies using their own realized action and information-label histories. -/
def FiniteHistoryOptimum : Prop :=
  ∀ {Z A : Type} (p : Model Z A) (v : Horizon.Optimum (CCM.horizonModel p))
    (n : ℕ) (initial : Z),
    IsGreatest {g | ∃ π : HistoryPolicy Z A, historyReward p π n [] initial = g}
      (v.value n initial)

end RestlessMatchings.Planning
