import Statements.ExactPriceRun
import Proofs.RationalPriceRun
import Proofs.PriceDecoder

namespace RestlessMatchings.CorrectedPricing
open scoped BigOperators

theorem priceDistanceAtStop : PriceDistanceAtStop := by
  intro n e Δ J M oracle F p hn hJ hm hr hc hf hs spec hp hd bal
  let u := 4*J^2
  obtain ⟨x,success,ok⟩ := rationalPriceRun n e Δ u M oracle F hn
    (by dsimp [u]; positivity) hm hr hc hf hs spec
  have positive := priceRunNonnegative success
  let xr := fun i : Fin n => ((x[i]:ℚ):ℝ)
  let pr := fun i => (p i:ℝ)
  let m := fun (v : Fin n) (j : Fin e) => (M v j:ℝ)
  let diff := fun i => xr i - pr i
  let res := fun i => xr i-localBudget m F xr i
  have low := (balancedPriceRegularity (Fin n) (Fin e) m F Δ (by positivity)
    (by intro i j; dsimp [m]; exact_mod_cast hm i j)
    (by intro i; simpa [m,← Rat.cast_sum] using (Rat.cast_le (K:=ℝ)).mpr (hr i))
    (by intro j; simpa [m,← Rat.cast_sum] using congrArg (Rat.castHom ℝ) (hc j)) hs
    xr pr (by intro i; dsimp [xr]; exact_mod_cast positive i)
    (by intro i; dsimp [pr]; exact_mod_cast hp i)).1
  change (∑ i, diff i^2) ≤ ∑ i, diff i * (res i-(pr i-localBudget m F pr i)) at low
  have zero (i) : pr i-localBudget m F pr i=0 := sub_eq_zero.mpr (bal i)
  simp_rw [zero,sub_zero] at low
  have l1 : (∑ i, |res i|) ≤ 1/(u:ℝ) := by
    have eq := (Rat.cast_le (K:=ℝ)).mpr ok
    push_cast at eq
    simpa only [res,xr,m,budgetCast M oracle F spec] using eq
  let norm := Real.sqrt (∑ i, diff i^2)
  have sq : norm^2 = ∑ i, diff i^2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have each (i) : |diff i| ≤ norm := by
    apply (le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Real.sqrt_nonneg _))
    rw [sq_abs,sq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (diff j)) (Finset.mem_univ i)
  have dot : (∑ i, diff i*res i) ≤ norm*∑ i, |res i| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (each i) (abs_nonneg _))
  have bound : norm ≤ 1/(u:ℝ) := by
    have := ((sq.le.trans low).trans dot).trans (mul_le_mul_of_nonneg_left l1 (Real.sqrt_nonneg _))
    have nonneg := Real.sqrt_nonneg (∑ i, diff i^2)
    have invpos : 0 ≤ 1/(u:ℝ) := by positivity
    nlinarith
  refine ⟨x,success,?_⟩
  intro i
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  simpa [diff,xr,pr,u] using (each i).trans bound

theorem exactPriceRun : ExactPriceRun := by
  intro n e Δ J M oracle F p hn hJ hm hr hc hf hs spec hp hd bal
  obtain ⟨x,success,close⟩ := priceDistanceAtStop n e Δ J M oracle F p hn hJ hm hr hc hf hs spec hp hd bal
  have positive := priceRunNonnegative success
  unfold exactPriceVector
  rw [success]
  apply congrArg some
  ext i hi : 1
  let v : Fin n := ⟨i,hi⟩
  let q : ℚ := x[v]
  have num : 0 ≤ q.num := Rat.num_nonneg.mpr (positive v)
  have rep : (q.num.toNat:ℚ)/q.den = q := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg num,Rat.num_div_den]
  have dec := (priceDecoderCorrect q.num.toNat q.den J q.den_pos).2.2 (p v) (hd v)
    (by rw [rep]; exact close v)
  simpa [q,v] using dec

#print axioms priceDistanceAtStop
#print axioms exactPriceRun
end RestlessMatchings.CorrectedPricing
