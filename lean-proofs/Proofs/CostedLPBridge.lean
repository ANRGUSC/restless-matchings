import Statements.CostedLPBridge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.DotProduct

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

lemma cast_dot (a b : V → ℚ) :
    ((∑ i, a i * b i : ℚ) : ℝ) = ∑ i, (a i : ℝ) * (b i : ℝ) := by
  change (Rat.castHom ℝ) (∑ i, a i * b i) = _
  rw [map_sum]
  simp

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

/-- Soundness over the reals of the rational primal and dual outputs. This
    also covers optimization against unknown irrational model parameters. -/
theorem OptimalOutput.realOptimal {A : Matrix I V ℚ} {b : I → ℚ} {c x : V → ℚ} {y : I → ℚ}
    (out : OptimalOutput A b c x y) :
    (∀ i, (∑ j, (A i j : ℝ) * (x j : ℝ)) ≤ (b i : ℝ)) ∧
    ∀ z : V → ℝ, (∀ i, (∑ j, (A i j : ℝ) * z j) ≤ (b i : ℝ)) →
      (∑ j, (c j : ℝ) * z j) ≤ ∑ j, (c j : ℝ) * (x j : ℝ) := by
  constructor
  · intro i
    have h : (∑ j, A i j * x j) ≤ b i := out.feasible i
    rw [← cast_dot]
    exact_mod_cast h
  intro z hz
  have dual (j : V) : (∑ i, (A i j : ℝ) * (y i : ℝ)) = (c j : ℝ) := by
    have h : (∑ i, A i j * y i) = c j := congrFun out.dual j
    rw [← cast_dot]
    exact_mod_cast h
  have eq : (∑ j, (c j : ℝ) * (x j : ℝ)) = ∑ i, (b i : ℝ) * (y i : ℝ) := by
    have h : (∑ j, c j * x j) = ∑ i, b i * y i := out.equality
    rw [← cast_dot, ← cast_dot]
    exact_mod_cast h
  rw [eq]
  calc
    _ = ∑ j, ∑ i, ((A i j : ℝ) * (y i : ℝ)) * z j := by
      simp_rw [← Finset.sum_mul, dual]
    _ = ∑ i, ∑ j, ((A i j : ℝ) * (y i : ℝ)) * z j := Finset.sum_comm
    _ = ∑ i, (∑ j, (A i j : ℝ) * z j) * (y i : ℝ) := by
      simp_rw [Finset.sum_mul, mul_right_comm]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hz i)
      (by exact_mod_cast out.nonnegative i))

theorem minimize_value [DecidableEq V] (v : V) (z : V → ℝ) :
    (∑ j, ((minimize v j : ℚ) : ℝ) * z j) = -z v := by
  classical
  simp [minimize, apply_ite Rat.cast, ite_mul]

/-- The fitting LP's optimal tag yields a policy fit optimal among real
    alternatives, even though the solver uses rational arithmetic. -/
theorem fitOutput {S : Type} [Fintype S] [DecidableEq S] (data : S → S → ℚ) (ρ p₀ : ℚ)
    {x : RedrawFit.Var S → ℚ} {y : RedrawFit.Row S → ℚ}
    (out : OptimalOutput (fitMatrix data ρ p₀) (fitRhs data ρ p₀) (minimize RedrawFit.radius) x y) :
    RedrawFit.Optimal data ρ p₀ (fun j => (x j : ℝ)) := by
  have ⟨feasible, optimal⟩ := out.realOptimal
  refine ⟨feasible, fun z hz => ?_⟩
  simpa only [minimize_value, neg_le_neg_iff] using optimal z hz

/-- The price LP's optimal tag yields both a minimizing price and the
    attaining potentials for the threshold tests. -/
theorem priceOutput {S D : Type} [Fintype S] [Fintype D] [DecidableEq S]
    (m : Planning.LocalLP.Input S D) (c : ℚ) {x : Option S → ℚ} {y : Option (S × D) → ℚ}
    (out : OptimalOutput (priceMatrix m c) (priceRhs m c) (minimize none) x y) :
    Planning.LocalLP.LPFeasible m c (x none : ℝ) (fun j => (x (some j) : ℝ)) ∧
    ∀ w v, Planning.LocalLP.LPFeasible m c w v → (x none : ℝ) ≤ w := by
  have ⟨feasible, optimal⟩ := out.realOptimal
  constructor
  · intro i
    simpa only [priceMatrix, priceRhs, Fintype.sum_option, Option.elim_none,
      Option.elim_some] using feasible i
  intro w v hv
  let z : Option S → ℝ := fun j => j.elim w v
  have hz (i) : (∑ j, (priceMatrix m c i j : ℝ) * z j) ≤ (priceRhs m c i : ℝ) := by
    simpa only [priceMatrix, priceRhs, z, Fintype.sum_option, Option.elim_none,
      Option.elim_some] using hv i
  simpa only [minimize_value, neg_le_neg_iff, z, Option.elim_none] using optimal z hz

theorem pricingAndFittingSolverOutputs : PricingAndFittingSolverOutputs :=
  ⟨fun _ _ _ _ _ m c _ _ => priceOutput m c, fun _ _ _ data ρ p₀ _ _ => fitOutput data ρ p₀⟩

#print axioms pricingAndFittingSolverOutputs
end RestlessMatchings.CostedLP
