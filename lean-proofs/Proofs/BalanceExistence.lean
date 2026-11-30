import Proofs.Balance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Contracting

namespace RestlessMatchings

open scoped BigOperators

private theorem orthant_nonexpansive {V : Type} [Fintype V] (x y : V → ℝ) :
    priceDistance (fun v => max (x v) 0) (fun v => max (y v) 0) ≤ priceDistance x y := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro v _
  simpa only [sq_abs] using
    (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (abs_max_sub_max_le_abs (x v) (y v) 0)

theorem balancedPriceExistence : BalancedPriceExistence := by
  classical
  intro V E _ _ M F Δ hΔ hM hrow hcol hpos hF
  let L := 1+2*Δ
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let K : NNReal := ⟨1 - 1/L, sub_nonneg.mpr ((div_le_one hL).mpr hL1)⟩
  let project (x : V → ℝ) := fun v => max (x v) 0
  let step (x : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
    WithLp.toLp 2 (priceStep M F L (project (fun v => x v)))
  have edist (x y : EuclideanSpace ℝ V) :
      dist x y = priceDistance (fun v => x v) (fun v => y v) := by
    simp only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs, priceDistance]
  have hc : ContractingWith K step := by
    constructor
    · change 1 - 1/L < (1 : ℝ)
      linarith [one_div_pos.mpr hL]
    · apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      rw [edist, edist]
      have h := balancedPriceContraction V E M F Δ hΔ hM hrow hcol hF
        (project (fun v => x v)) (project (fun v => y v))
        (fun v => le_max_right _ _) (fun v => le_max_right _ _)
      exact h.trans (mul_le_mul_of_nonneg_left
        (orthant_nonexpansive (fun v => x v) (fun v => y v)) K.2)
  let p := hc.fixedPoint step
  have hp : step p = p := hc.fixedPoint_isFixedPt
  have heq (v : V) : priceStep M F L (project (fun i => p i)) v = p v :=
    congrArg (fun z : EuclideanSpace ℝ V => z v) hp
  have hn (v : V) : 0 ≤ p v := by rw [← heq]; exact le_max_right _ _
  have hproj : project (fun i => p i) = fun i => p i :=
    funext fun i => max_eq_left (hn i)
  have hb (v : V) : 0 ≤ localBudget M F (fun i => p i) v :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hM v e) (hpos e _
      (Finset.sum_nonneg fun i _ => mul_nonneg (hM i e) (hn i)))
  have balance (v : V) : p v = localBudget M F (fun i => p i) v := by
    have hv := heq v
    rw [hproj] at hv
    unfold priceStep at hv
    have hr : 0 ≤ p v - (p v - localBudget M F (fun i => p i) v) / L := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hL).mpr
      nlinarith [mul_nonneg (hn v) (sub_nonneg.mpr hL1), hb v]
    rw [max_eq_left hr] at hv
    have hd : (p v - localBudget M F (fun i => p i) v) / L = 0 := by linarith
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hd).resolve_right hL.ne')
  refine ⟨fun i => p i, ⟨hn,balance⟩, ?_⟩
  intro y hy
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have hfix : Function.IsFixedPt step u := by
    apply PiLp.ext
    intro i
    change priceStep M F L (project y) i = y i
    have hproj' : project y = y := funext fun v => max_eq_left (hy.1 v)
    rw [hproj']
    unfold priceStep
    rw [← hy.2 i, sub_self, zero_div, sub_zero, max_eq_left (hy.1 i)]
  exact funext fun i => congrArg (fun z : EuclideanSpace ℝ V => z i) (hc.fixedPoint_unique hfix)

#print axioms balancedPriceExistence

end RestlessMatchings
