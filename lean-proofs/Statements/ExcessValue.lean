import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.CompleteField
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RestlessMatchings
namespace LocalPlanner

open scoped BigOperators

/-- The finite primal used for a single edge. Each index in A denotes one
    of the candidate integer ages. Transition rows may depend on that age. -/
structure Occupation {K A : Type} [Fintype K] [Fintype A]
    (age : A → ℕ) (P : K → A → K → ℝ) where
  plays : K → A → ℝ
  nonneg : ∀ k a, 0 ≤ plays k a
  time : ∑ k, ∑ a, (age a : ℝ) * plays k a ≤ 1
  flow : ∀ j, (∑ k, ∑ a, plays k a * P k a j) = ∑ a, plays j a

variable {K A : Type} [Fintype K] [Fintype A] {age : A → ℕ} {P : K → A → K → ℝ}

noncomputable def playMass (x : Occupation age P) := ∑ k, ∑ a, x.plays k a

noncomputable def rewardRate (r : K → ℝ) (x : Occupation age P) :=
  ∑ k, ∑ a, r k * x.plays k a

noncomputable def excessValue (age : A → ℕ) (P : K → A → K → ℝ) (r : K → ℝ) (c : ℝ) :=
  sSup (Set.range (fun x : Occupation age P => rewardRate r x - c * playMass x))

/-- Nonnegativity, nonincreasing one-Lipschitz dependence on price, and
    convexity for the finite local occupation LP's optimal value. -/
def ExcessValueProperties : Prop :=
  ∀ (K A : Type) [Fintype K] [Fintype A] (age : A → ℕ) (P : K → A → K → ℝ)
    (r : K → ℝ), (∀ a, 1 ≤ age a) → (∀ k, r k ≤ 1) →
    let F := excessValue age P r
    (∀ c, 0 ≤ F c) ∧
    (∀ a b, a ≤ b → 0 ≤ F a - F b ∧ F a - F b ≤ b - a) ∧
    (∀ a b u v, 0 ≤ u → 0 ≤ v → u + v = 1 →
      F (u*a + v*b) ≤ u*F a + v*F b)

end LocalPlanner
end RestlessMatchings
