import Statements.RedrawApprox
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max

namespace RestlessMatchings.RedrawFit
open scoped BigOperators

/-- Coordinates are the persistence, TV radius, redraw weights, and cell deviations. -/
abbrev Var (S : Type) := Bool ⊕ (S ⊕ (S × S))
/-- The four scalar rows, two families of state rows, and three families of cell rows. -/
abbrev Row (S : Type) := Fin 4 ⊕ ((Bool × S) ⊕ (Fin 3 × (S × S)))

def theta {S : Type} : Var S := .inl false
def radius {S : Type} : Var S := .inl true
def weight {S : Type} (j : S) : Var S := .inr (.inl j)
def error {S : Type} (i j : S) : Var S := .inr (.inr (i,j))

variable {S : Type} [Fintype S] [DecidableEq S]

def basis (i : Var S) : Var S → ℚ := fun j => if j=i then 1 else 0
def cell (i j : S) : Var S → ℚ :=
  (if i=j then basis theta else 0) + basis (weight j)

/-- A rational inequality (coefficient row, right-hand side). All rows are
written with ≤, so normalization uses two inequalities. -/
def row (data : S → S → ℚ) (ρ p₀ : ℚ) : Row S → (Var S → ℚ) × ℚ
  | .inl 0 => (-basis theta, 0)
  | .inl 1 => (basis theta, ρ)
  | .inl 2 => (basis theta + ∑ j, basis (weight j), 1)
  | .inl 3 => (-(basis theta + ∑ j, basis (weight j)), -1)
  | .inr (.inl (false,j)) => (-basis (weight j), 0)
  | .inr (.inl (true,i)) => ((∑ j, basis (error i j)) - basis radius - basis radius, 0)
  | .inr (.inr (0,i,j)) => (-cell i j, -p₀)
  | .inr (.inr (1,i,j)) => (cell i j - basis (error i j), data i j)
  | .inr (.inr (2,i,j)) => (-cell i j - basis (error i j), -(data i j))

section Field
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def evaluate (a : Var S → ℚ) (x : Var S → K) : K := ∑ j, (a j : K) * x j

def Feasible (data : S → S → ℚ) (ρ p₀ : ℚ) (x : Var S → K) : Prop :=
  ∀ r, evaluate (row data ρ p₀ r).1 x ≤ ((row data ρ p₀ r).2 : K)

def entry (t : K) (ω : S → K) (i j : S) := (if i=j then t else 0) + ω j
def Regular (ρ p₀ : ℚ) (t : K) (ω : S → K) : Prop :=
  0 ≤ t ∧ t ≤ (ρ:K) ∧ (∀ j, 0 ≤ ω j) ∧ (∑ j, ω j) = 1-t ∧
    ∀ i j, (p₀:K) ≤ entry t ω i j

def rowTV (data : S → S → ℚ) (t : K) (ω : S → K) (i : S) :=
  (∑ j, |entry t ω i j-(data i j:K)|)/2

def maxTV [Nonempty S] (data : S → S → ℚ) (t : K) (ω : S → K) :=
  Finset.univ.sup' Finset.univ_nonempty (rowTV data t ω)

def extend (t : K) (ω : S → K) (b : K) (u : S → S → K) : Var S → K
  | .inl false => t
  | .inl true => b
  | .inr (.inl j) => ω j
  | .inr (.inr (i,j)) => u i j

def Optimal (data : S → S → ℚ) (ρ p₀ : ℚ) (x : Var S → K) : Prop :=
  Feasible data ρ p₀ x ∧ ∀ y, Feasible data ρ p₀ y → x radius ≤ y radius
end Field

/-- Both feasible radius slices and the complete minimizer set of the rational
LP agree with maximum-row-TV projection. The field can be ℚ or ℝ. -/
def RedrawLP : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (data : S → S → ℚ) (ρ p₀ : ℚ) (t : K) (ω : S → K),
    (∀ b : K, (Regular ρ p₀ t ω ∧ maxTV data t ω ≤ b) ↔
      ∃ u, Feasible data ρ p₀ (extend t ω b u)) ∧
    ((Regular ρ p₀ t ω ∧ ∀ t' ω', Regular ρ p₀ t' ω' → maxTV data t ω ≤ maxTV data t' ω') ↔
      ∃ u, Optimal data ρ p₀ (extend t ω (maxTV data t ω) u)) ∧
    Fintype.card (Var S) = (Fintype.card S)^2 + Fintype.card S + 2 ∧
    Fintype.card (Row S) = 3*(Fintype.card S)^2 + 2*Fintype.card S + 4

/-- The linear weights represent exactly the paper's persistent-redraw kernels.
The last equality identifies the objective with the existing finite-row TV. -/
def RedrawParameterization : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (data : S → S → ℚ)
    (ρ p₀ : ℚ), ρ < 1 → ∀ (t : ℝ) (ω : S → ℝ),
    Regular ρ p₀ t ω ↔ ∃ π : S → ℝ, 0 ≤ t ∧ t ≤ ρ ∧ (∀ j, 0 ≤ π j) ∧
      (∑ j, π j) = 1 ∧ (∀ j, ω j = (1-t)*π j) ∧
      (∀ i j, (p₀:ℝ) ≤ redrawKernel t π i j) ∧
      ∀ i, rowTV data t ω i = finiteRowTV ((redrawKernel t π) i) (fun j => data i j)

end RestlessMatchings.RedrawFit
