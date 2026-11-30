import Statements.CorrectedPricingEncoding
import Mathlib.Tactic.Ring

namespace RestlessMatchings.CorrectedPricing
open scoped BigOperators

private theorem denSum {I : Type} (S : Finset I) (v : I → ℚ) (Z : ℕ)
    (bound : ∀ i ∈ S, (v i).den ∣ Z) : (∑ i ∈ S, v i).den ∣ Z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (Rat.add_den_dvd_lcm _ _).trans
      (Nat.lcm_dvd (bound i (Finset.mem_insert_self ..))
        (ih (fun j hj => bound j (Finset.mem_insert_of_mem hj))))

theorem activeCellEncoding : ActiveCellEncoding := by
  intro e n Δ d A R D I _ r x dets reward coord
  let Z := R * ∏ j, D j
  constructor
  · intro j
    have prod : D j ∣ ∏ t, D t := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    constructor
    · exact denSum _ _ Z (fun i _ => (coord j i).trans (prod.trans (dvd_mul_left _ _)))
    · exact denSum _ _ Z (fun i _ => (Rat.mul_den_dvd _ _).trans
        (mul_dvd_mul (reward j i) ((coord j i).trans prod)))
  · intro nv dv di en re hn hΔ hd hA hR
    have basis : (d*A)^d ≤ 2^(d*(di+en)) := by
      calc
        _ ≤ (2^di * 2^en)^d := Nat.pow_le_pow_left (Nat.mul_le_mul hd hA) d
        _ = _ := by rw [← pow_add, ← pow_mul, Nat.mul_comm]
    have allBases : (∏ j, D j) ≤ 2^(e*d*(di+en)) := by
      calc
        _ ≤ ∏ _j : Fin e, 2^(d*(di+en)) :=
          Finset.prod_le_prod' (fun j _ => (dets j).trans basis)
        _ = _ := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
          apply congrArg (fun k => (2:ℕ)^k)
          ring
    have hZ : Z ≤ 2^(re+e*d*(di+en)) := by
      rw [pow_add]
      exact Nat.mul_le_mul hR allBases
    calc
      _ ≤ (2^nv * (2^(re+e*d*(di+en))*2^dv))^n :=
        Nat.pow_le_pow_left (Nat.mul_le_mul hn (Nat.mul_le_mul hZ hΔ)) n
      _ = _ := by simp only [← pow_add, ← pow_mul]; congr 1 <;> ring

#print axioms activeCellEncoding
end RestlessMatchings.CorrectedPricing
