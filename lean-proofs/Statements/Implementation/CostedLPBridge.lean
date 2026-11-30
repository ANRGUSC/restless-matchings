import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Statements.CostedLPBridge

namespace RestlessMatchings.CostedLP
open Matrix
open scoped BigOperators

variable {I V : Type} [Fintype I] [Fintype V]

lemma cast_dot (a b : V → ℚ) :
    ((∑ i, a i * b i : ℚ) : ℝ) = ∑ i, (a i : ℝ) * (b i : ℝ) := by
  change (Rat.castHom ℝ) (∑ i, a i * b i) = _
  rw [map_sum]
  simp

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

end RestlessMatchings.CostedLP
