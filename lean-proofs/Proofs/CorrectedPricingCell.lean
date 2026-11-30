import Statements.CorrectedPricingCell
import Proofs.CorrectedPricing
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Int.Star

namespace RestlessMatchings.CorrectedPricing
open Matrix
open scoped BigOperators

theorem activeCellPriceRecovery : ActiveCellPriceRecovery := by
  intro n e Z Δ M a s F p hZ incidence degree slopes
  let m := M.map (Int.cast : ℤ → ℝ)
  dsimp only
  intro balanced active
  change ∀ j, F j (endpointPrice m p j) =
    ((a j:ℝ)-(s j:ℝ)*endpointPrice m p j)/Z at active
  let A := Matrix.diagonal (fun _ : Fin n => (Z:ℤ)) +
    M * Matrix.diagonal s * M.transpose
  let b := M *ᵥ a
  have formula (i j : Fin n) : A i j =
      (if i=j then (Z:ℤ) else 0) + ∑ t, M i t * s t * M j t := by
    simp [A,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.transpose_apply]
  have entries (i j : Fin n) : (A i j).natAbs ≤ Z*(1+Δ) := by
    have term (t) : M i t*s t*M j t ≤ M i t*(Z:ℤ) :=
      (mul_le_of_le_one_right (mul_nonneg (incidence i t).1 (slopes t).1) (incidence j t).2).trans
        (mul_le_mul_of_nonneg_left (slopes t).2 (incidence i t).1)
    have sums := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => term t)
    rw [← Finset.sum_mul] at sums
    have d := mul_le_mul_of_nonneg_right (degree i) (show (0:ℤ) ≤ Z by positivity)
    have nonneg : 0 ≤ A i j := by
      rw [formula]
      refine add_nonneg (by split <;> positivity) (Finset.sum_nonneg fun t _ => ?_)
      exact mul_nonneg (mul_nonneg (incidence _ _).1 (slopes _).1) (incidence _ _).1
    have diag : (if i=j then (Z:ℤ) else 0) ≤ (Z:ℤ) := by split <;> simp
    have hi : A i j ≤ (Z:ℤ)*(1+Δ) := by rw [formula]; nlinarith
    rw [← Nat.cast_le (α:=ℤ),← Int.abs_eq_natAbs,abs_of_nonneg nonneg]
    exact_mod_cast hi
  have pd : A.PosDef := by
    apply Matrix.PosDef.add_posSemidef
    · exact Matrix.PosDef.diagonal (fun _ => Int.natCast_pos.mpr hZ)
    · simpa using (Matrix.PosSemidef.diagonal (fun j => (slopes j).1)).mul_mul_conjTranspose_same M
  have nonsing : A.det ≠ 0 := by
    intro h
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have positive := pd.dotProduct_mulVec_pos hv
    simp [he] at positive
  have system : A.map (Int.cast : ℤ → ℝ) *ᵥ p = (fun i => (b i:ℝ)) := by
    funext i
    have star := balanced i
    change p i = ∑ j, (M i j:ℝ) * F j (endpointPrice m p j) at star
    simp_rw [active] at star
    have scaled := congrArg (fun u : ℝ => u*Z) star
    try dsimp only at scaled
    rw [Finset.sum_mul] at scaled
    simp_rw [mul_assoc,div_mul_cancel₀ _ (show (Z:ℝ) ≠ 0 by exact_mod_cast hZ.ne')] at scaled
    have cross : (A.map (Int.cast : ℤ → ℝ) *ᵥ p) i =
        Z*p i + ∑ t, (M i t:ℝ) * ((s t:ℝ) * endpointPrice m p t) := by
      change (∑ j, ((A i j:ℤ):ℝ) * p j) = _
      simp_rw [formula,Int.cast_add,Int.cast_sum,Int.cast_mul,add_mul]
      rw [Finset.sum_add_distrib]
      congr 1
      · simp [apply_ite, ite_mul]
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        simp [endpointPrice,m,Finset.mul_sum,mul_assoc]
    rw [cross]
    change _ = ((∑ t, M i t*a t : ℤ):ℝ)
    push_cast
    simp_rw [mul_sub,Finset.sum_sub_distrib] at scaled
    linarith [mul_comm (Z:ℝ) (p i)]
  intro i
  obtain ⟨q,hq,_,hd⟩ := (integerPriceSystem n (Z*(1+Δ)) A b entries nonsing).2 p system i
  refine ⟨q,hq,hd, ?_⟩
  intro x close
  apply exactPriceReconstruction _ x q hd
  rwa [hq]

#print axioms activeCellPriceRecovery
end RestlessMatchings.CorrectedPricing
