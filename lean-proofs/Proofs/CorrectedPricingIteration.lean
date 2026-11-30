import Statements.CorrectedPricingIteration
import Proofs.CorrectedPricing
import Proofs.DyadicPrices

namespace RestlessMatchings.CorrectedPricing
open scoped BigOperators

theorem roundedExactPriceRecovery : RoundedExactPriceRecovery := by
  intro n J E _ M F Δ p hn hJ hΔ hm hr hc hf hs hp hd bal
  let ξ := 1/(4*(J:ℝ)^2)
  let L := 1+2*Δ
  let den := 2^(priceBits L n ξ)
  let seq := roundedPrices M F L den
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  obtain ⟨rep,k,hk,hres⟩ := dyadicPrices n E M F Δ ξ hn hΔ hξ hm hr hc hf hs
  refine ⟨k,hk,?_⟩
  let diff := fun i => seq k i - (p i:ℝ)
  let res := fun i => seq k i - localBudget M F (seq k) i
  have nonneg (i) : 0 ≤ seq k i := by
    obtain ⟨a,_,eq⟩ := rep k i
    change 0 ≤ roundedPrices M F L den k i
    rw [eq]
    positivity
  have hmono := (balancedPriceRegularity (Fin n) E M F Δ hΔ hm hr hc hs
    (seq k) (fun j => (p j:ℝ)) nonneg hp).1
  change (∑ i, diff i^2) ≤ ∑ i, diff i * (res i - ((p i:ℝ) - _)) at hmono
  have zero (i) : (p i:ℝ) - localBudget M F (fun j => (p j:ℝ)) i = 0 :=
    sub_eq_zero.mpr (bal i)
  simp_rw [zero,sub_zero] at hmono
  let norm := Real.sqrt (∑ i, diff i ^ 2)
  have sq : norm^2 = ∑ i, diff i^2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have each (i) : |diff i| ≤ norm := by
    apply (le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Real.sqrt_nonneg _))
    rw [sq_abs,sq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (diff j)) (Finset.mem_univ i)
  have ub : (∑ i, diff i*res i) ≤ norm*∑ i, |res i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (each i) (abs_nonneg _))
  have norm_bound : norm ≤ ξ := by
    have bounds := ((sq.le.trans hmono).trans ub).trans
      (mul_le_mul_of_nonneg_left hres (Real.sqrt_nonneg _))
    nlinarith
  intro i
  have near := (each i).trans norm_bound
  exact ⟨rep k i,near,exactPriceReconstruction J (seq k i) (p i) (hd i) near⟩

#print axioms roundedExactPriceRecovery
end RestlessMatchings.CorrectedPricing
