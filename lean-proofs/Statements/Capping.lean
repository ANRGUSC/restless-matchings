import Statements.Prediction

namespace RestlessMatchings.Capping
open Prediction

/-- Finite-planner corollary: approximate a true, uncapped model with a
fitted kernel that records at most D transitions since the last observation. -/
def PredictionError : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (P Q : S → Law S) (μ : Law S)
    (ρ Δ : ℝ), 0 ≤ ρ → ρ < 1 → 0 ≤ Δ →
    (∀ x y, TVLe (Q x) (Q y) ρ) → (∀ x, TVLe (P x) (Q x) Δ) →
    ∀ y D : ℕ, TVLe (predict Q μ y) (predict Q μ (min y D)) (ρ^D) ∧
      TVLe (predict P μ y) (predict Q μ (min y D)) ((1-ρ)⁻¹*Δ+ρ^D)

end RestlessMatchings.Capping
