import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic

namespace RestlessMatchings

open scoped BigOperators

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For discrete ages starting at one, the age-dependent factor is indexed by
    the number of slots past age one. The switching weights themselves do not
    depend on age. Strict positivity of the transition matrix makes every
    off-diagonal switching weight positive. -/
def MonotoneSeparable (P : Matrix S S ℝ) : Prop :=
  ∃ (f : S → ℕ → ℝ) (ν : S → S → ℝ),
    (∀ i, 0 < f i 0) ∧ (∀ i, Monotone (f i)) ∧
    ∀ (a : ℕ) (i j : S), i ≠ j → (P ^ (a + 1)) i j = f i a * ν i j

/-- The row obtained by retaining the current state with probability θ
    and otherwise sampling a common distribution π. -/
noncomputable def redrawKernel (θ : ℝ) (π : S → ℝ) : Matrix S S ℝ :=
  θ • (1 : Matrix S S ℝ) + (1 - θ) • Matrix.of (fun _ j => π j)

def PersistentRedraw (P : Matrix S S ℝ) : Prop :=
  ∃ (θ : ℝ) (π : S → ℝ), 0 ≤ θ ∧ θ < 1 ∧ (∀ j, 0 ≤ π j) ∧
    (∑ j, π j) = 1 ∧ P = redrawKernel θ π

/-- Proposition "Characterization", on a finite state space with the
    manuscript's standing lower bound of two states. -/
def RedrawCharacterization (S : Type*) [Fintype S] [DecidableEq S] [Nontrivial S] : Prop :=
  ∀ P : Matrix S S ℝ, (∀ i j, 0 < P i j) → (∀ i, ∑ j, P i j = 1) →
    (MonotoneSeparable P ↔ PersistentRedraw P)

/-- Closed contract for the theorem's independent type audit. Every finite
    state space admits an equivalent indexing in this universe. -/
def PaperRedrawCharacterization : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nontrivial S], RedrawCharacterization S

end RestlessMatchings
