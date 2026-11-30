import Statements.ExcessValue
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Rat.Cast.Order

namespace RestlessMatchings.LocalPlanner

open Matrix
open scoped BigOperators
variable {S D : Type} [Fintype S] [Fintype D] [DecidableEq S]

/-- One time row with its slack, followed by one flow-conservation row per state. -/
def occupationMatrix (age : D → ℕ) (P : S → D → S → ℚ) :
    Matrix (Option S) (Option (S × D)) ℚ
  | none,none => 1
  | none,some (_,a) => age a
  | some _,none => 0
  | some j,some (k,a) => (if k=j then 1 else 0) - P k a j

def occupationRhs : Option S → ℚ
  | none => 1
  | some _ => 0

noncomputable def occupationCost (r : S → ℝ) (price : ℝ) : Option (S × D) → ℝ
  | none => 0
  | some (k,_) => price-r k

/-- The explicit rational standard-form system represents exactly the
finite occupation programs in the paper, including the objective for any
real activation price. Its feasible region contains the idle point and
is contained in the unit box. The single extra coordinate is time slack. -/
def OccupationEncoding : Prop :=
  ∀ (S D : Type) [Fintype S] [Fintype D] [DecidableEq S]
    (age : D → ℕ) (P : S → D → S → ℚ) (r : S → ℝ) (price : ℝ),
    (∀ a, 1 ≤ age a) →
    let A := (occupationMatrix age P).map (Rat.cast : ℚ → ℝ)
    let b := fun i : Option S => (occupationRhs i : ℝ)
    let feasible := fun x : Option (S × D) → ℝ => 0 ≤ x ∧ A *ᵥ x = b
    let p := fun i a j => (P i a j : ℝ)
    (∃ x, feasible x) ∧
    (∀ x, feasible x → ∀ j, x j ≤ 1) ∧
    ∀ w : ℝ, (∃ x, feasible x ∧ occupationCost r price ⬝ᵥ x = -w) ↔
      ∃ y : Occupation age p, rewardRate r y - price*playMass y = w

end RestlessMatchings.LocalPlanner
