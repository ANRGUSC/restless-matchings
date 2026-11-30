import Statements.Prediction
import Mathlib.Algebra.Group.Fin.Basic

namespace RestlessMatchings.Regret

/-- Channel assigned to user i by the c-th assignment in the cyclic cover. -/
def channel {m n : ℕ} (hmn : m ≤ n) (i : Fin m) (c : Fin n) := i.castLE hmn + c

def CyclicPartition : Prop :=
  ∀ {m n : ℕ} [NeZero n] (h : m ≤ n),
    (∀ c, Function.Injective (fun i => channel h i c)) ∧
    ∀ (i : Fin m) (j : Fin n), ∃! c, channel h i c = j

/-- The fixed-q bound assembled from the estimation event and conditional
exploitation reward. The expectation ranges over exploration histories. -/
def RegretDecomposition : Prop :=
  ∀ (Ω : Type) (law : Prediction.Law Ω) (good : Ω → Prop) [DecidablePred good]
    (T C q : ℕ) (H Λ β B δ g comparator : ℝ) (earn : Ω → ℝ),
    C*(q+1) ≤ T → 0 ≤ H → 0 ≤ Λ → 0 ≤ β → 0 ≤ B → g ≤ H →
    comparator ≤ (T:ℝ)*g+B → comparator ≤ (T:ℝ)*H →
    (∀ x, 0 ≤ earn x) →
    (∀ x, good x → ((T-C*(q+1):ℕ):ℝ)*g -
      2*((T-C*(q+1):ℕ):ℝ)*H*(Λ+Λ^2)*β-B ≤ earn x) →
    law.mean (fun x => if good x then (0:ℝ) else 1) ≤ δ →
    comparator-law.mean earn ≤ H*C*(q+1)+2*H*(Λ+Λ^2)*T*β+2*B+δ*H*T

end RestlessMatchings.Regret
