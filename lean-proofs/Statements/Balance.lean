import Mathlib.Data.Real.Sqrt

namespace RestlessMatchings

open scoped BigOperators

/-- M is the unsigned vertex-edge incidence matrix. A column in the
    manuscript has exactly two unit entries. -/
noncomputable def endpointPrice {V E : Type*} [Fintype V]
    (M : V → E → ℝ) (prices : V → ℝ) (e : E) : ℝ :=
  ∑ v, M v e * prices v

noncomputable def localBudget {V E : Type*} [Fintype V] [Fintype E]
    (M : V → E → ℝ) (F : E → ℝ → ℝ) (prices : V → ℝ) (v : V) : ℝ :=
  ∑ e, M v e * F e (endpointPrice M prices e)

noncomputable def priceStep {V E : Type*} [Fintype V] [Fintype E]
    (M : V → E → ℝ) (F : E → ℝ → ℝ) (L : ℝ) (prices : V → ℝ) (v : V) : ℝ :=
  max (prices v - (prices v - localBudget M F prices v) / L) 0

noncomputable def priceDistance {V : Type*} [Fintype V] (prices otherPrices : V → ℝ) : ℝ :=
  Real.sqrt (∑ v, (prices v - otherPrices v)^2)

/-- The contraction of the projected price iteration on the nonnegative
    orthant. Only local value functions at nonnegative prices enter. -/
def BalancedPriceContraction : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E]
    (M : V → E → ℝ) (F : E → ℝ → ℝ) (Δ : ℝ),
    0 ≤ Δ → (∀ v e, 0 ≤ M v e) → (∀ v, ∑ e, M v e ≤ Δ) →
    (∀ e, ∑ v, M v e = 2) →
    (∀ e a b, 0 ≤ a → a ≤ b → 0 ≤ F e a - F e b ∧ F e a - F e b ≤ b-a) →
    ∀ prices otherPrices : V → ℝ, (∀ v, 0 ≤ prices v) → (∀ v, 0 ≤ otherPrices v) →
      let L := 1 + 2 * Δ
      priceDistance (priceStep M F L prices) (priceStep M F L otherPrices) ≤
        (1 - 1/L) * priceDistance prices otherPrices

/-- Existence and uniqueness of the nonnegative solution to the paper's
    coupled endpoint-price equations. -/
def BalancedPriceExistence : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E]
    (M : V → E → ℝ) (F : E → ℝ → ℝ) (Δ : ℝ),
    0 ≤ Δ → (∀ v e, 0 ≤ M v e) → (∀ v, ∑ e, M v e ≤ Δ) →
    (∀ e, ∑ v, M v e = 2) →
    (∀ e a, 0 ≤ a → 0 ≤ F e a) →
    (∀ e a b, 0 ≤ a → a ≤ b → 0 ≤ F e a - F e b ∧ F e a - F e b ≤ b-a) →
    ∃! prices : V → ℝ, (∀ v, 0 ≤ prices v) ∧ (∀ v, prices v = localBudget M F prices v)

/-- The price residual's strong monotonicity and Euclidean Lipschitz
    estimates used to turn distance to the minimizer into an error budget. -/
def BalancedPriceRegularity : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E]
    (M : V → E → ℝ) (F : E → ℝ → ℝ) (Δ : ℝ),
    0 ≤ Δ → (∀ v e, 0 ≤ M v e) → (∀ v, ∑ e, M v e ≤ Δ) →
    (∀ e, ∑ v, M v e = 2) →
    (∀ e a b, 0 ≤ a → a ≤ b → 0 ≤ F e a - F e b ∧ F e a - F e b ≤ b-a) →
    ∀ prices otherPrices : V → ℝ, (∀ v, 0 ≤ prices v) → (∀ v, 0 ≤ otherPrices v) →
      let r := fun p v => p v - localBudget M F p v
      (∑ v, (prices v - otherPrices v)^2) ≤ ∑ v, (prices v - otherPrices v) * (r prices v - r otherPrices v) ∧
      priceDistance (r prices) (r otherPrices) ≤ (1 + 2*Δ) * priceDistance prices otherPrices

end RestlessMatchings
