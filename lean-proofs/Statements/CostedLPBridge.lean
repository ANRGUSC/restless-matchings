import Statements.LocalPriceLP
import Statements.RedrawLP
import Mathlib.Data.Matrix.Mul

namespace RestlessMatchings.CostedLP
open Matrix
open scoped BigOperators

variable {I V : Type} [Fintype I] [Fintype V]

/-- The checkable optimal output of a rational maximization solver for
    `Ax ≤ b`. The solver also returns a dual multiplier. -/
structure OptimalOutput (A : Matrix I V ℚ) (b : I → ℚ) (c : V → ℚ)
    (x : V → ℚ) (y : I → ℚ) : Prop where
  feasible : A *ᵥ x ≤ b
  nonnegative : 0 ≤ y
  dual : A.transpose *ᵥ y = c
  equality : c ⬝ᵥ x = b ⬝ᵥ y

/-- A nonzero objective entry of minus one turns the maximizer into a
    minimizer of the designated coordinate. -/
def minimize [DecidableEq V] (v : V) : V → ℚ := fun j => if v=j then -1 else 0

variable {S D : Type} [Fintype S] [DecidableEq S]

def priceMatrix (m : Planning.LocalLP.Input S D) (c : ℚ) :
    Matrix (Option (S × D)) (Option S) ℚ := fun i =>
  let r := Planning.LocalLP.row m c i
  fun j => j.elim r.1 r.2.1

def priceRhs (m : Planning.LocalLP.Input S D) (c : ℚ) (i : Option (S × D)) : ℚ :=
  (Planning.LocalLP.row m c i).2.2

def fitMatrix (data : S → S → ℚ) (ρ p₀ : ℚ) : Matrix (RedrawFit.Row S) (RedrawFit.Var S) ℚ :=
  fun i => (RedrawFit.row data ρ p₀ i).1

def fitRhs (data : S → S → ℚ) (ρ p₀ : ℚ) (i : RedrawFit.Row S) : ℚ :=
  (RedrawFit.row data ρ p₀ i).2

/-- The successful rational solver output supplies precisely the two real
    optima used by the planner and learner. -/
def PricingAndFittingSolverOutputs : Prop :=
  (∀ (S D : Type) [Fintype S] [Fintype D] [DecidableEq S]
    (m : Planning.LocalLP.Input S D) (c : ℚ)
    (x : Option S → ℚ) (y : Option (S × D) → ℚ),
    OptimalOutput (priceMatrix m c) (priceRhs m c) (minimize none) x y →
    Planning.LocalLP.LPFeasible m c (x none : ℝ) (fun j => (x (some j) : ℝ)) ∧
      ∀ w v, Planning.LocalLP.LPFeasible m c w v → (x none : ℝ) ≤ w) ∧
  ∀ (S : Type) [Fintype S] [DecidableEq S] (data : S → S → ℚ) (ρ p₀ : ℚ)
    (x : RedrawFit.Var S → ℚ) (y : RedrawFit.Row S → ℚ),
    OptimalOutput (fitMatrix data ρ p₀) (fitRhs data ρ p₀) (minimize RedrawFit.radius) x y →
    RedrawFit.Optimal data ρ p₀ (fun j => (x j : ℝ))

end RestlessMatchings.CostedLP
