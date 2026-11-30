import Statements.Planning
import Statements.Horizon

namespace RestlessMatchings.CCM
open Planning Prediction

def horizonModel {Z A : Type} (p : Model Z A) : Horizon.Process Z A :=
  ⟨p.reward, p.next⟩

/-- Finite-horizon policy accounting for the fixed-q bound of Theorem 1.
The exploration history determines the fitted model, starting label, and
earned reward. The event and the two perturbation bounds are the inputs
from the estimation and componentwise perturbation lemmas. -/
def FiniteRegret : Prop :=
  ∀ {Z A Ω : Type} (p : Model Z A) (sp : Solution p)
    (v : Horizon.Optimum (horizonModel p)) (initial : Z)
    (law : Law Ω) (good : Ω → Prop) [DecidablePred good]
    (fit : Ω → Model Z A) (sq : (x : Ω) → Solution (fit x))
    (after : Ω → Z) (exploration : Ω → ℝ)
    (T C q : ℕ) (H Λ β B δ : ℝ),
    C*(q+1) ≤ T → 0 ≤ H → 0 ≤ Λ → 0 ≤ β → 0 ≤ B →
    (∀ z a, 0 ≤ p.reward z a ∧ p.reward z a ≤ H) →
    sp.gain ≤ H → SpanAtMost sp.bias B →
    (∀ x, 0 ≤ exploration x) → (∀ x, SpanAtMost (sq x).bias B) →
    (∀ x, good x → Within p (fit x) sp.bias (H*(Λ+Λ^2)*β) ∧
                    Within p (fit x) (sq x).bias (H*(Λ+Λ^2)*β)) →
    law.mean (fun x => if good x then (0:ℝ) else 1) ≤ δ →
    v.value T initial - law.mean (fun x => exploration x +
      blockReward p (sq x).select (T-C*(q+1)) (after x)) ≤
      H*C*(q+1)+2*H*(Λ+Λ^2)*T*β+2*B+δ*H*T
end RestlessMatchings.CCM
