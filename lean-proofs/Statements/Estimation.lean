import Statements.Prediction
import Mathlib.Analysis.SpecialFunctions.Exp

namespace RestlessMatchings.Estimation
open RestlessMatchings.Prediction

/-- The n successive states after the supplied initial state. -/
def Steps (S : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => S × Steps S n

noncomputable def paths {S : Type} (P : S → Law S) (s : S) :
    (n : ℕ) → Law (Steps S n)
  | 0 => Law.point ()
  | n + 1 => (P s).bind fun y => (paths P y n).map fun ys => (y, ys)

noncomputable def indicator {S : Type} (F : S → Prop) (s : S) : ℝ := by
  classical
  exact if F s then 1 else 0

noncomputable def probability {S : Type} (μ : Law S) (F : S → Prop) : ℝ :=
  μ.mean (indicator F)

/-- The count of departures from a in n transitions. -/
noncomputable def departures {S : Type} (a s : S) : (n : ℕ) → Steps S n → ℝ
  | 0, _ => 0
  | n + 1, (y, ys) => indicator (· = a) s + departures a y n ys

/-- Centered number of observed transitions from a into the destination set F. -/
noncomputable def centered {S : Type} (a : S) (F : S → Prop) (p : ℝ) (s : S) :
    (n : ℕ) → Steps S n → ℝ
  | 0, _ => 0
  | n + 1, (y, ys) =>
    indicator (· = a) s * (indicator F y - p) + centered a F p y n ys

/-- Finite-sample departure-count and transition-numerator inequalities for a
single edge, state and destination set. The initial state is arbitrary. -/
def RowConcentration : Prop :=
  ∀ (S : Type) (P : S → Law S) (s a : S) (F : S → Prop) (p₀ : ℝ),
    0 ≤ p₀ → (∀ x, p₀ ≤ probability (P x) (· = a)) →
    ∀ (n : ℕ) (k r : ℝ), 0 ≤ k → 0 ≤ r → r ≤ 1 →
    let μ := paths P s (n + 1)
    let N := departures a s (n + 1)
    let M := centered a F (probability (P a) F) s (n + 1)
    probability μ (fun ys => N ys < p₀ * n / 2) ≤ Real.exp (-p₀ * n / 8) ∧
    probability μ (fun ys => r * N ys ≤ M ys ∧ k ≤ N ys) ≤ Real.exp (-k * r^2 / 8)

end RestlessMatchings.Estimation
