import Statements.CorrectedPricing
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RestlessMatchings.CorrectedPricing
open Matrix
open scoped BigOperators
noncomputable section

def positiveCoordinates {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => 0 < x j)

def standardOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : Fin n → ℝ) : Prop :=
  0 ≤ x ∧ A *ᵥ x = b ∧
  ∀ y, 0 ≤ y → A *ᵥ y = b → c ⬝ᵥ x ≤ c ⬝ᵥ y

/-- Attainment suffices for the existence of a basic optimizer, even for
a real objective against rational constraint data. Every optimal point
of minimum support has independent positive columns. -/
def MinimumSupportColumns : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ),
    (∃ x, standardOptimal A b c x) →
    (∃ x, standardOptimal A b c x ∧ ∀ y, standardOptimal A b c y →
      (positiveCoordinates x).card ≤ (positiveCoordinates y).card) ∧
    ∀ x, standardOptimal A b c x →
      (∀ y, standardOptimal A b c y → (positiveCoordinates x).card ≤ (positiveCoordinates y).card) →
      LinearIndependent ℝ (fun j : positiveCoordinates x => A.col j.val)

/-- Given an attained standard-form LP with integral equations and an
arbitrary real objective, there is an optimal vector whose coordinates
share one basis determinant. The witness identifies the actual rows
and columns of the input matrix forming the nonsingular square minor. -/
def OptimalBasicMinor : Prop :=
  ∀ (m n B : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℝ),
    (∀ i j, (A i j).natAbs ≤ B) →
    let a := A.map (Int.cast : ℤ → ℝ)
    let rhs := fun i => (b i:ℝ)
    (∃ x, standardOptimal a rhs c x) →
    ∃ x : Fin n → ℚ, standardOptimal a rhs c (fun i => (x i:ℝ)) ∧
    ∃ (k : ℕ) (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin n),
      k ≤ m ∧ k ≤ n ∧
      let minor := A.submatrix row col
      minor.det ≠ 0 ∧ minor.det.natAbs ≤ (k*B)^k ∧
      (∀ j, (x j).den ∣ minor.det.natAbs) ∧ (∀ j, 0 < x j ↔ j ∈ Set.range col)

def rowDen {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m) :=
  (b i).den * ∏ j, (A i j).den

def clearCoeff (z : ℕ) (q : ℚ) : ℤ := (z/q.den : ℕ)*q.num

/-- No optimizer or basis is supplied for this reduction. A nonempty,
bounded feasible region is enough for a rational optimal basic solution
against any real cost vector. Each row of the rational equations is first
cleared by the product of its input denominators including the right side. -/
def BoundedRationalProgram : Prop :=
  ∀ (m n B : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Fin n → ℝ),
    let a := A.map (Rat.cast : ℚ → ℝ)
    let rhs := fun i => (b i:ℝ)
    let U : Matrix (Fin m) (Fin n) ℤ := fun i j => clearCoeff (rowDen A b i) (A i j)
    (∀ i j, (U i j).natAbs ≤ B) →
    (∃ x, 0 ≤ x ∧ a *ᵥ x = rhs) →
    (∃ bound : Fin n → ℝ, ∀ x, 0 ≤ x → a *ᵥ x = rhs → x ≤ bound) →
    ∃ x : Fin n → ℚ, standardOptimal a rhs c (fun i => (x i:ℝ)) ∧
    ∃ (k : ℕ) (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin n),
      k ≤ m ∧ k ≤ n ∧
      let minor := U.submatrix row col
      minor.det ≠ 0 ∧ minor.det.natAbs ≤ (k*B)^k ∧
      (∀ j, (x j).den ∣ minor.det.natAbs) ∧ (∀ j, 0 < x j ↔ j ∈ Set.range col)

def CorrectedPricingBasis : Prop := MinimumSupportColumns ∧ OptimalBasicMinor ∧ BoundedRationalProgram

end
end RestlessMatchings.CorrectedPricing
