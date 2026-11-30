import Statements.RedrawRuntimeRows
import Proofs.RedrawRuntimeBits

namespace RestlessMatchings.RedrawRuntime.Binary

private theorem sum_spec (xs : List Word) (w : ℕ) (width : ∀ x ∈ xs, x.length ≤ w) :
    value (sumWords xs).1 = (xs.map value).sum ∧ (sumWords xs).1.length ≤ w+xs.length ∧
    (sumWords xs).2 ≤ 1+xs.length*(w+xs.length+3) := by
  induction xs with
  | nil => simp [sumWords,value]
  | cons x xs ih =>
    obtain ⟨eq,sz,cost⟩ := ih (fun a ha => width a (List.mem_cons_of_mem x ha))
    have hx := width x List.mem_cons_self
    obtain ⟨ae,al,ac⟩ := add_spec x (sumWords xs).1 false
    simp only [sumWords,List.length_cons,List.map_cons,List.sum_cons,ae,eq,Bool.toNat_false,
      Nat.add_zero]
    refine ⟨True.intro,by omega,?_⟩
    have steps : (add x (sumWords xs).1 false).2 ≤ w+xs.length+1 := by omega
    nlinarith only [cost,steps,Nat.zero_le xs.length]

theorem empiricalRowRuntime : EmpiricalRowRuntime := by
  intro s q _ initial history i counts states w st hw
  let xs := List.ofFn counts
  have widths : ∀ x ∈ xs, List.length x ≤ w := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact (hw j).2
  obtain ⟨ve,sz,cost⟩ := sum_spec xs w widths
  have length : xs.length = s := List.length_ofFn
  let n := ∑ j, RedrawFit.count i j initial q history
  have total : value (sumWords xs).1 = n := by
    rw [ve]
    simp only [xs,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    exact Finset.sum_congr rfl (fun j _ => (hw j).1)
  have cz := cmp_spec (sumWords xs).1 [] true
  have isZero : (leDigits (sumWords xs).1 [] true).1 = true ↔ n=0 := by
    rw [cz.1,total]; simp [value]
  rw [length] at sz cost
  have ccost : (leDigits (sumWords xs).1 [] true).2 ≤ w+s+1 := by
    simpa only [cz.2,List.length_nil,Nat.max_zero,Nat.add_le_add_iff_right] using sz
  let row := prepareRow states xs
  have steps : row.cost ≤ 3+s*(w+s+3)+(w+s) := by
    change (sumWords xs).2+(leDigits (sumWords xs).1 [] true).2+1 ≤ _
    omega
  by_cases hz : n=0
  · have z := isZero.mpr hz
    change 0 < value row.denominator ∧ _ ∧ _ ∧ _
    have den : row.denominator = states := by simp [row,prepareRow,z]
    refine ⟨by rw [den,st]; exact Nat.pos_of_ne_zero (NeZero.ne s),?_,steps,
      by rw [den]; exact le_max_left _ _⟩
    intro j
    change (value (row.numerator (counts j)) : ℚ)/value row.denominator = _
    have num : row.numerator (counts j) = [true] := by simp [row,prepareRow,PreparedRow.numerator,z]
    rw [num,den,st]
    simp [value,RedrawRegret.uniformEmpirical,show (∑ k, RedrawFit.count i k initial q history) = 0 from hz]
  · have z : (leDigits (sumWords xs).1 [] true).1 ≠ true := fun h => hz (isZero.mp h)
    change 0 < value row.denominator ∧ _ ∧ _ ∧ _
    have den : row.denominator = (sumWords xs).1 := by simp [row,prepareRow,z]
    refine ⟨by rw [den,total]; omega,?_,steps,by rw [den]; exact sz.trans (le_max_right _ _)⟩
    intro j
    change (value (row.numerator (counts j)) : ℚ)/value row.denominator = _
    rw [den,total]
    have num : row.numerator (counts j) = counts j := by simp [row,prepareRow,PreparedRow.numerator,z]
    rw [num,(hw j).1]
    simp only [RedrawRegret.uniformEmpirical,RedrawFit.empiricalMatrix,← show n =
      ∑ k, RedrawFit.count i k initial q history from rfl,if_neg hz]

#print axioms empiricalRowRuntime
end RestlessMatchings.RedrawRuntime.Binary
