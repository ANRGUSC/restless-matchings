import Statements.RedrawRuntimeDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

namespace RestlessMatchings.RedrawRuntime
open scoped BigOperators

theorem learnerIncidence : LearnerIncidence := by
  intro m n hmn
  have coords (i : Fin (m+n)) (e : Fin (m*n)) :
      ((Planning.BPMRuntime.graphIncidence (leftIndex m n) (rightIndex m n) i e):ℚ) =
        graphIncidence m n i e := by
    obtain ⟨v,rfl⟩ := (vertexNumber m n).surjective i
    cases v with
    | inl x =>
      simp only [graphIncidence,vertexNumber,
        finSumFinEquiv_apply_left,Planning.BPMRuntime.graphIncidence,Fin.addCases_left,leftIndex]
      split <;> norm_num <;> assumption
    | inr y =>
      simp only [graphIncidence,vertexNumber,
        finSumFinEquiv_apply_right,Planning.BPMRuntime.graphIncidence,Fin.addCases_right,rightIndex]
      split <;> norm_num <;> assumption
  have flags (i : Fin (m+n)) (e : Fin (m*n)) :
      ((Planning.BPMRuntime.graphIncidence (leftIndex m n) (rightIndex m n) i e):ℚ) =
        if observedMask m n i e then 1 else 0 := by
    refine Fin.addCases (fun x => ?_) (fun y => ?_) i
    · by_cases h : leftIndex m n e=x <;> simp [Planning.BPMRuntime.graphIncidence,observedMask,h]
    · by_cases h : rightIndex m n e=y <;> simp [Planning.BPMRuntime.graphIncidence,observedMask,h]
  refine ⟨coords,flags,?_⟩
  intro i
  simp_rw [←flags,coords]
  rw [← (edgeNumber m n).sum_comp (fun e => graphIncidence m n i e)]
  rcases h : (vertexNumber m n).symm i with x|y
  · rw [Fintype.sum_prod_type_right]; simp [graphIncidence,h]
  · rw [Fintype.sum_prod_type]; simpa [graphIncidence,h] using (Nat.cast_le.mpr hmn : (m:ℚ)≤n)

#print axioms learnerIncidence
end RestlessMatchings.RedrawRuntime
