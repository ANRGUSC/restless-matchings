import Statements.PricePrecision

namespace RestlessMatchings.CorrectedPricing
open LocalPlanner
open scoped BigOperators

private theorem productBound {I : Type} [Fintype I] (f : I → ℕ) :
    (∏ i, f i) ≤ 2^(∑ i, (f i).size) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun i _ => (Nat.lt_size_self (f i)).le)

private theorem clearedBound {S D : Type} [Fintype S] [Fintype D] [DecidableEq S]
    (age : D → ℕ) (P : S → D → S → ℚ) (i : Option S) (k : Option (S × D)) :
    ((clearedOccupation age P i k).natAbs) ≤ 2^(occupationRowBits age P i) := by
  classical
  let row := occupationMatrix age P i
  let z := (occupationRhs i).den * ∏ j, (row j).den
  have scale : z ≤ 2^((occupationRhs i).den.size + ∑ j, (row j).den.size) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self _).le (productBound _)
  have width := Finset.le_sup (f:=fun t => (row t).num.natAbs.size) (Finset.mem_univ k)
  have num := (Nat.lt_size_self (row k).num.natAbs).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) width)
  change (((z/(row k).den : ℕ) : ℤ)*(row k).num).natAbs ≤ _
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  unfold occupationRowBits
  rw [pow_add]
  exact Nat.mul_le_mul ((Nat.div_le_self ..).trans scale) num

theorem pricePrecision : PricePrecision := by
  classical
  intro e n Δ S D _ _ _ age P r
  let d := max 1 (Finset.univ.sup (fun j => Fintype.card (S j)+1))
  let B := Finset.univ.sup (fun j => Finset.univ.sup (occupationRowBits (age j) (P j)))
  let A := max 1 (Finset.univ.sup (fun j => Finset.univ.sup (fun i => Finset.univ.sup
    (fun k => ((clearedOccupation (age j) (P j)) i k).natAbs))))
  let rb := ∑ j, ∑ i, (r j i).den.size
  let R := ∏ j, ∏ i, (r j i).den
  have hb : A ≤ 2^B := by
    apply max_le (Nat.one_le_two_pow)
    apply Finset.sup_le
    intro j _
    apply Finset.sup_le
    intro i _
    apply Finset.sup_le
    intro k _
    apply (clearedBound (age j) (P j) i k).trans
    apply Nat.pow_le_pow_right (by decide)
    exact (Finset.le_sup (f:=occupationRowBits (age j) (P j)) (Finset.mem_univ i)).trans
      (Finset.le_sup (f:=fun j => Finset.univ.sup (occupationRowBits (age j) (P j))) (Finset.mem_univ j))
  have hr : R ≤ 2^rb := by
    dsimp only [R,rb]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun j _ => productBound (fun i => (r j i).den))
  let bits := n*(n.size+rb+e*d*(d.size+B)+(1+Δ).size)
  have main : (n*(R*((d*A)^d)^e*(1+Δ)))^n ≤ 2^bits := by
    calc
      _ ≤ (2^n.size*(2^rb*((2^d.size*2^B)^d)^e*2^(1+Δ).size))^n :=
        Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.lt_size_self _).le
          (Nat.mul_le_mul (Nat.mul_le_mul hr (Nat.pow_le_pow_left
            (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.lt_size_self _).le hb) d) e))
            (Nat.lt_size_self _).le)) n
      _ = _ := by simp only [← pow_add,← pow_mul]; congr 1; dsimp only [bits]; ring
  refine ⟨main,?_⟩
  change 4*((n*(R*((d*A)^d)^e*(1+Δ)))^n)^2 ≤ 2^(2*bits+2)
  calc
    _ ≤ 4*(2^bits)^2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left main 2)
    _ = _ := by rw [pow_add,pow_mul']; ring

#print axioms pricePrecision
end RestlessMatchings.CorrectedPricing
