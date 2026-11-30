import Statements.CostedLPBridge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Statements.Implementation.CostedLPBridge

namespace RestlessMatchings.CostedLP
open Matrix
open scoped BigOperators

variable {I V : Type} [Fintype I] [Fintype V]

/-- Decode the consecutively numbered rational primal and dual registers
    using the same explicit enumerations that were used to write the matrix. -/
theorem OptimalOutput.decode {m d : ℕ} (rows : I ≃ Fin m) (cols : V ≃ Fin d)
    {A : Matrix I V ℚ} {b : I → ℚ} {c : V → ℚ} {x : Fin d → ℚ} {y : Fin m → ℚ}
    (out : OptimalOutput (A.submatrix rows.symm cols.symm) (b ∘ rows.symm)
      (c ∘ cols.symm) x y) :
    OptimalOutput A b c (x ∘ cols) (y ∘ rows) := by
  constructor
  · intro i
    have h := out.feasible (rows i)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply] at h ⊢
    rw [← cols.sum_comp (fun j => A i (cols.symm j) * x j)] at h
    simpa using h
  · exact fun i => out.nonnegative (rows i)
  · funext j
    have h := congrFun out.dual (cols j)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.submatrix_apply] at h ⊢
    rw [← rows.sum_comp (fun i => A (rows.symm i) j * y i)] at h
    simpa using h
  · have h := out.equality
    simp only [dotProduct, Function.comp_apply] at h ⊢
    rw [← cols.sum_comp (fun j => c (cols.symm j) * x j),
      ← rows.sum_comp (fun i => b (rows.symm i) * y i)] at h
    simpa using h

/-- A feasible input excludes the infeasibility tag of a rational LP solver. -/
theorem feasible_excludes_farkas {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix I V K} {b : I → K} {z : V → K}
    (feasible : A *ᵥ z ≤ b) {y : I → K} (nonnegative : 0 ≤ y)
    (null : A.transpose *ᵥ y = 0) : 0 ≤ b ⬝ᵥ y := by
  have h := dotProduct_le_dotProduct_of_nonneg_left feasible nonnegative
  simpa only [dotProduct_mulVec, ← Matrix.mulVec_transpose, null, zero_dotProduct,
    dotProduct_comm y b] using h

omit [Fintype I] in
/-- A finite optimum excludes the solver's unit-gain recession direction. -/
theorem finite_excludes_ray {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix I V K} {b : I → K} {c : V → K}
    {u : K} (bounded : ∀ z : V → K, A *ᵥ z ≤ b → c ⬝ᵥ z ≤ u)
    {x v : V → K} (feasible : A *ᵥ x ≤ b) (recession : A *ᵥ v ≤ 0) :
    c ⬝ᵥ v ≠ 1 := by
  intro gain
  let t := u - c ⬝ᵥ x + 1
  have ht : 0 ≤ t := by
    have := bounded x feasible
    dsimp [t]
    linarith
  have hz : A *ᵥ (x + t • v) ≤ b := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    intro i
    change (A *ᵥ x) i + t * (A *ᵥ v) i ≤ b i
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (recession i))).trans (feasible i)
  have h := bounded _ hz
  rw [dotProduct_add, dotProduct_smul, gain] at h
  change c ⬝ᵥ x + t * 1 ≤ u at h
  dsimp [t] at h
  linarith

theorem pricingAndFittingSolverOutputs : PricingAndFittingSolverOutputs :=
  ⟨fun _ _ _ _ _ m c _ _ => priceOutput m c, fun _ _ _ data ρ p₀ _ _ => fitOutput data ρ p₀⟩

#print axioms pricingAndFittingSolverOutputs
end RestlessMatchings.CostedLP
