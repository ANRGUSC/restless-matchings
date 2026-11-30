import Statements.DyadicPrices
import Proofs.RoundedPrices

namespace RestlessMatchings
open scoped BigOperators

theorem dyadicPrices : DyadicPrices := by
  intro N E _ M F Δ ξ hN hΔ hξ hm hr hc hf hsec
  let L := 1+2*Δ
  let den := 2^(priceBits L N ξ)
  let p := roundedPrices M F L den
  have d : 0 < den := by dsimp [den]; positivity
  have dp : 0 < (den:ℝ) := Nat.cast_pos.mpr d
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hLp : 0 < L := by linarith
  have lower : 2*L^2*N/ξ ≤ (den:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog Nat.one_lt_two _))
  have precision : 1/(den:ℝ) ≤ ξ/(2*L^2*N) := by
    apply (div_le_div_iff₀ dp (by positivity)).mpr
    linarith [(div_le_iff₀ hξ).mp lower]
  constructor
  · have rep (j : ℕ) : ∀ v, ∃ a : ℕ, (a:ℝ) ≤ Δ*den ∧ p j v = a/(den:ℝ) := by
      induction j with
      | zero =>
        intro v
        exact ⟨0, by simpa only [Nat.cast_zero] using mul_nonneg hΔ dp.le,
          by simp [p,roundedPrices]⟩
      | succ j ih =>
        intro v
        have pos (i) : 0 ≤ p j i := by obtain ⟨a,_,eq⟩ := ih i; rw [eq]; positivity
        have up (i) : p j i ≤ Δ := by
          obtain ⟨a,bd,eq⟩ := ih i
          rw [eq]; exact (div_le_iff₀ dp).mpr bd
        have budget : localBudget M F (p j) v ≤ Δ := by
          refine le_trans (Finset.sum_le_sum fun e _ => ?_) (hr v)
          exact mul_le_of_le_one_right (hm v e) (hf e _ (Finset.sum_nonneg fun i _ =>
            mul_nonneg (hm i e) (pos i))).2
        let y := priceStep M F L (p j) v
        have y0 : 0 ≤ y := le_max_right _ _
        have y1 : y ≤ Δ := by
          apply max_le _ hΔ
          apply sub_le_iff_le_add.mpr
          have b := mul_nonneg (sub_nonneg.mpr (up v)) (sub_nonneg.mpr hL)
          have hh : (p j v-Δ)*L ≤ p j v - localBudget M F (p j) v := by linarith
          linarith [(le_div_iff₀ hLp).mpr hh]
        exact ⟨⌊y*den⌋₊, (Nat.floor_le (mul_nonneg y0 dp.le)).trans
            (mul_le_mul_of_nonneg_right y1 dp.le), rfl⟩
    exact rep
  · exact roundedPriceResidual N E M F Δ ξ den hN hΔ hξ d hm hr hc hf hsec precision

#print axioms dyadicPrices
end RestlessMatchings
