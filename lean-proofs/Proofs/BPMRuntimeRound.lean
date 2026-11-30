import Statements.BPMRuntimeRound
import Proofs.BPMRuntimePriceSweep

namespace RestlessMatchings.Planning.BPMRuntime
open CorrectedPricing
open scoped BigOperators

set_option maxHeartbeats 800000 in
theorem bipartitePriceSweep_correct : BipartitePriceSweep := by
  intro u v e B w z one L grid p left right mask solve scalar maskSpec hz ho hL hLb hg hgb hp hsolve
    prices M ref query out
  let last := fun j => p ((left j).castAdd v)
  let next := fun j => p ((right j).natAdd u)
  let call := fun j => queryEdgeWords grid (last j) (next j) (solve j)
  have room (j) : (last j).value + (next j).value < 2^w := by
    have hpow : (2:ℕ)^(B+1) < 2^w := Nat.pow_lt_pow_right (by decide) (by
      dsimp only [w]; nlinarith [Nat.zero_le (e*(B+1))])
    rw [pow_succ] at hpow
    have hi := hp ((left j).castAdd v)
    have hj := hp ((right j).natAdd u)
    dsimp only [last,next]; omega
  have computed (j) : (((last j).plus (next j)).1.value:ℚ)/grid.value = query j := by
    rw [decodeAdd _ _ (room j)]
    simp [query,prices,last,next,add_div] <;> rfl
  have same (j) : (call j).1 = (solve j (query j)).1 := by
    dsimp only [call,queryEdgeWords]; rw [computed]
  have fees (j) : (call j).2 ≤ (solve j (query j)).2 + 10*w+4 := by
    dsimp only [call,queryEdgeWords]; rw [computed]
    have ad := (Word.binaryArithmetic w (last j) (next j)).2.2.2.1
    omega
  have answer (j) : let v := (solve j (query j)).1
      0<v.2.value ∧ v.1.value ≤ v.2.value ∧ v.2.value ≤ 2^B ∧ prefixValue (prefixNumbers v) = scalar j (query j) := by
    rw [← computed j,decodeAdd _ _ (room j),Nat.cast_add,add_div]
    exact hsolve j
  obtain ⟨round,work⟩ := graphSweepCost (u+v) e B z one L grid p mask call
    hz ho hL hLb hg hgb hp (fun j => by
      rw [same]; exact ⟨(answer j).1,(answer j).2.1,(answer j).2.2.1⟩)
  have endpoint (j) : (∑ i, M i j*prices[i]) = query j := by
    rw [Fin.sum_univ_add]
    simp [query,M,graphIncidence,ite_mul]
  have budgets : Vector.ofFn (fun i => ∑ j, if mask i j then prefixValue (prefixNumbers (call j).1) else 0) =
      priceBudgets M scalar prices := by
    apply Vector.ext
    intro i hi
    simp only [priceBudgets,Vector.getElem_ofFn,endpoint,same]
    apply Finset.sum_congr rfl
    intro j _
    have m := maskSpec ⟨i,hi⟩ j
    change M ⟨i,hi⟩ j = _ at m
    rw [m,(answer j).2.2.2]
    cases mask ⟨i,hi⟩ j <;> simp
  have charges := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => fees j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at charges
  refine ⟨?_,?_⟩
  · rw [budgets] at round
    exact round
  · change (graphPriceSweep z one L grid p mask call).2 ≤ _
    calc
      _ ≤ _ := work
      _ ≤ ((∑ j, (solve j (query j)).2) + e*(10*w)+e*4) + 3 + e*(2*w+3) +
          (u+v)*(vertexUpdateBudget w e+e*(2*w+4)+w+e+7) := by
            gcongr
            simpa [Nat.mul_add,Nat.add_assoc] using charges
      _ = _ := by ring

#print axioms bipartitePriceSweep_correct

end RestlessMatchings.Planning.BPMRuntime
