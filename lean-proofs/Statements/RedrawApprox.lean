import Statements.Redraw
import Mathlib.Data.Real.Sqrt

namespace RestlessMatchings

open scoped BigOperators

noncomputable def finiteRowTV {S : Type*} [Fintype S] (p q : S → ℝ) : ℝ :=
  (∑ j, |p j - q j|) / 2

/-- The three age truncation statements in the efficient-redraw proof. -/
def RedrawAgeTruncation : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (θ ρ : ℝ) (π : S → ℝ),
    0 ≤ θ → θ ≤ ρ → ρ < 1 → (∀ j, 0 ≤ π j) → (∑ j, π j) = 1 →
    ∀ (D : ℕ), Monotone (fun y : ℕ => 1 - θ ^ min y D) ∧
      (∀ y ≥ D, 1 - θ ^ min y D = 1 - θ ^ D) ∧
      ∀ (i : S) (y : ℕ),
        let Q := redrawKernel θ π
        finiteRowTV ((Q ^ y) i) ((Q ^ min y D) i) ≤ ρ ^ D ∧
        ∀ (p : S → ℝ) (d : ℝ), finiteRowTV p ((Q ^ y) i) ≤ d →
          finiteRowTV p ((Q ^ min y D) i) ≤ d + ρ ^ D

/-- Bit budget for the powers used to construct the capped transition LP.
    Rational powers here need no fraction reduction. -/
def RedrawPowerCoefficients : Prop :=
  ∀ (a b k n : ℕ), 0 < b → a < 2 ^ k → b < 2 ^ k →
    ((a : ℚ) / b) ^ n = ((a ^ n : ℕ) : ℚ) / ((b ^ n : ℕ) : ℚ) ∧
    a ^ n ≤ 2 ^ (k * n) ∧ b ^ n ≤ 2 ^ (k * n)

/-- The rounded-iteration bound in the paper, from the one-step contraction.
    N is the vertex count; x(k) is Euclidean distance to the balanced prices. -/
def RedrawRoundingBound : Prop :=
  ∀ (N : ℕ) (L Δ ξ e : ℝ) (x : ℕ → ℝ), 0 < N → 1 ≤ L → 0 ≤ e →
    x 0 ≤ Real.sqrt N * Δ →
    (∀ k, x (k+1) ≤ (1 - 1/L) * x k + e) →
    (∀ k, x k ≤ (1 - 1/L) ^ k * Real.sqrt N * Δ + L * e) ∧
    ∀ k, (1 - 1/L) ^ k * Real.sqrt N * Δ ≤ ξ / (2 * L * Real.sqrt N) →
      e ≤ Real.sqrt N * (ξ / (2 * L^2 * N)) →
      L * Real.sqrt N * x k ≤ ξ

/-- The two finite-dimensional norm estimates used for dyadic rounding
    and for converting the gradient residual to its total absolute value. -/
def RedrawCoordinateNorms : Prop :=
  ∀ (N : ℕ) (r : Fin N → ℝ) (δ : ℝ), 0 ≤ δ → (∀ i, |r i| ≤ δ) →
    Real.sqrt (∑ i, r i ^ 2) ≤ Real.sqrt N * δ ∧
    (∑ i, |r i|) ≤ Real.sqrt N * Real.sqrt (∑ i, r i ^ 2)

end RestlessMatchings
