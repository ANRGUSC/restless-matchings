import Statements.BPMRuntimeExactPlan
import Proofs.BPMRuntimeGraphPrice
import Mathlib.Algebra.BigOperators.Fin

namespace RestlessMatchings.Planning.BPMRuntime
open BPM Matrix
open scoped BigOperators

private theorem graph_columns {u v e} (left : Fin e → Fin u) (right : Fin e → Fin v) :
    (∀ i j, 0 ≤ graphIncidence left right i j ∧ graphIncidence left right i j ≤ 1) ∧
      (∀ j, ∑ i, graphIncidence left right i j = 2) := by
  let M := graphIncidence left right
  have ml (i : Fin u) (j) : M (i.castAdd v) j = if left j=i then 1 else 0 := by
    simp [M,graphIncidence]
  have mr (i : Fin v) (j) : M (i.natAdd u) j = if right j=i then 1 else 0 := by
    simp [M,graphIncidence]
  have range (i j) : 0 ≤ M i j ∧ M i j ≤ 1 := by
    induction i using Fin.addCases with
    | left i => rw [ml]; split <;> decide
    | right i => rw [mr]; split <;> decide
  have cs (j) : ∑ i, M i j = 2 := by
    rw [Fin.sum_univ_add]
    simp [ml,mr] <;> norm_num
  exact ⟨range,cs⟩

private theorem bipartite_balance {u v e} (left : Fin e → Fin u) (right : Fin e → Fin v)
    (F : Fin e → ℚ → ℚ) (p : Fin (u+v) → ℚ)
    (bal : ∀ i, p i = ∑ j, (graphIncidence left right i j:ℚ) *
      F j (∑ k, (graphIncidence left right k j:ℚ)*p k)) :
    residualNorm left right (fun j => (F j (p ((left j).castAdd v)+p ((right j).natAdd u)):ℝ))
      (fun x => (p (x.castAdd v):ℝ)) (fun y => (p (y.natAdd u):ℝ)) = 0 := by
  let M := graphIncidence left right
  have ml (i : Fin u) (j) : M (i.castAdd v) j = if left j=i then 1 else 0 := by
    simp [M,graphIncidence]
  have mr (i : Fin v) (j) : M (i.natAdd u) j = if right j=i then 1 else 0 := by
    simp [M,graphIncidence]
  have price (j) : (∑ i, (M i j:ℚ)*p i) = p ((left j).castAdd v)+p ((right j).natAdd u) := by
    rw [Fin.sum_univ_add]
    simp [ml,mr,ite_mul]
  let xw := fun j => F j (p ((left j).castAdd v)+p ((right j).natAdd u))
  change ∀ i, p i = ∑ j, (M i j:ℚ)*F j (∑ k, (M k j:ℚ)*p k) at bal
  have vl (i : Fin u) : (p (i.castAdd v):ℝ) = vertexPrice left (fun j => (xw j:ℝ)) i := by
    have a := bal (i.castAdd v)
    simp only [price,ml,apply_ite Int.cast,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul] at a
    rw [a]
    push_cast
    unfold vertexPrice
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : left j=i <;> simp [h,xw]
  have vr (i : Fin v) : (p (i.natAdd u):ℝ) = vertexPrice right (fun j => (xw j:ℝ)) i := by
    have a := bal (i.natAdd u)
    simp only [price,mr,apply_ite Int.cast,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul] at a
    rw [a]
    push_cast
    unfold vertexPrice
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : right j=i <;> simp [h,xw]
  change residualNorm left right (fun j => (xw j:ℝ)) _ _ = 0
  have lzero (i : Fin u) : |(p (i.castAdd v):ℝ)-vertexPrice left (fun j => (xw j:ℝ)) i| = 0 :=
    by rw [vl i,sub_self,abs_zero]
  have rzero (i : Fin v) : |(p (i.natAdd u):ℝ)-vertexPrice right (fun j => (xw j:ℝ)) i| = 0 :=
    by rw [vr i,sub_self,abs_zero]
  simp only [residualNorm,lzero,rzero,Finset.sum_const_zero,zero_add]

private theorem read_vector {n} (out : Option (Vector (Option ℚ) n)) (p : Fin n → ℚ)
    (h : out = some (Vector.ofFn fun i => some (p i))) (i) : vertexAt out i = p i := by
  rw [h]; simp [vertexAt]

set_option maxHeartbeats 800000 in
theorem exactBipartitePrices : ExactBipartitePrices := by
  intro u v e s d K ch data left right solve H out lp rp solution
  let M := graphIncidence left right
  obtain ⟨range,cols⟩ := graph_columns left right
  obtain ⟨p,result,np,bal⟩ := graphPriceFromLPs (u+v) e s d K ch data M solve H range cols
  have value : ∀ i, vertexAt out i = p i := read_vector out p result
  have l (i : Fin u) : lp i = p (i.castAdd v) := value _
  have r (i : Fin v) : rp i = p (i.natAdd u) := value _
  have edge (j) : (solution j).x none = priceAnswerValue solve j (p ((left j).castAdd v)+p ((right j).natAdd u)) := by
    change priceAnswerValue solve j (lp (left j)+rp (right j)) = _
    rw [l,r]
  refine ⟨by simpa only [value] using result,fun i => (l i).symm ▸ np _,fun i => (r i).symm ▸ np _,?_⟩
  simp only [edge,l,r]
  exact bipartite_balance left right (priceAnswerValue solve) p bal

#print axioms exactBipartitePrices

end RestlessMatchings.Planning.BPMRuntime
