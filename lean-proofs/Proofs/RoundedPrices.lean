import Statements.RoundedPrices
import Proofs.BalanceExistence
import Proofs.RedrawApprox
import Proofs.RedrawCutoff

namespace RestlessMatchings
open scoped BigOperators
noncomputable section

private theorem gridError (den : ℕ) (hd : 0 < den) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ gridPrice den x ∧ |gridPrice den x-x| ≤ 1/(den:ℝ) := by
  have d : 0 < (den:ℝ) := by exact_mod_cast hd
  have down := Nat.floor_le (mul_nonneg hx d.le)
  have up := Nat.lt_floor_add_one (x*den)
  unfold gridPrice
  refine ⟨by positivity, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ d).mpr down))]
  field_simp [d.ne']
  linarith

private theorem triangle {V : Type} [Fintype V] (p q s : V → ℝ) :
    priceDistance p s ≤ priceDistance p q + priceDistance q s := by
  let emb := fun x : V → ℝ => (WithLp.toLp 2 x : EuclideanSpace ℝ V)
  have d (x y : V → ℝ) : dist (emb x) (emb y) = priceDistance x y := by
    simp [emb, EuclideanSpace.dist_eq, Real.dist_eq, priceDistance]
  simpa only [d] using dist_triangle (emb p) (emb q) (emb s)

theorem roundedPriceResidual : RoundedPriceResidual := by
  classical
  intro N E _ M F Δ ξ den hN hΔ hξ hden hM hrow hcol hF hsec
  dsimp only
  intro precision
  let L := 1+2*Δ
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hLp : 0 < L := by linarith
  have npos : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs := Real.sqrt_pos.mpr npos
  let s := Real.sqrt (N:ℝ)
  have hs2 : s*s=N := by simpa [s,pow_two] using Real.sq_sqrt npos.le
  obtain ⟨p,⟨pp,bal⟩,_⟩ := balancedPriceExistence (Fin N) E M F Δ hΔ hM hrow hcol
    (fun e a ha => (hF e a ha).1) hsec
  have start (v : Fin N) : |0-p v| ≤ Δ := by
    rw [zero_sub, abs_neg,abs_of_nonneg (pp v),bal v]
    refine le_trans (Finset.sum_le_sum fun e _ => ?_) (hrow v)
    exact mul_le_of_le_one_right (hM v e) (hF e _ (Finset.sum_nonneg fun i _ => mul_nonneg (hM i e) (pp i))).2
  have fixed : priceStep M F L p = p := by
    funext v
    simp [priceStep,← bal v, max_eq_left (pp v)]
  let x := roundedPrices M F L den
  have xp (k : ℕ) (v : Fin N) : 0 ≤ x k v := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact (gridError den hden _ (le_max_right _ _)).1
  have xd (k : ℕ) : priceDistance (x (k+1)) p ≤
      (1-1/L)*priceDistance (x k) p + s*(1/(den:ℝ)) := by
    let y := priceStep M F L (x k)
    have hr := (redrawCoordinateNorms N (fun v => x (k+1) v - y v) (1/(den:ℝ))
      (by positivity) (fun v => (gridError den hden _ (le_max_right _ _)).2)).1
    have hc := balancedPriceContraction (Fin N) E M F Δ hΔ hM hrow hcol hsec (x k) p (xp k) pp
    change priceDistance y (priceStep M F L p) ≤ _ at hc
    rw [fixed] at hc
    change priceDistance (x (k+1)) y ≤ s*(1/(den:ℝ)) at hr
    calc
      _ ≤ priceDistance (x (k+1)) y + priceDistance y p := triangle _ _ _
      _ ≤ s*(1/(den:ℝ)) + (1-1/L)*priceDistance (x k) p := add_le_add hr hc
      _ = _ := add_comm _ _
  have h0 : priceDistance (x 0) p ≤ s*Δ := (redrawCoordinateNorms N _ Δ hΔ start).1
  have bound := (redrawRoundingBound N L Δ ξ (s*(1/(den:ℝ))) (fun k => priceDistance (x k) p)
    hN hL (by dsimp [s]; positivity) h0 xd).2
  let t := ⌈2*L*N*Δ/ξ⌉₊+1
  have ht : 1 ≤ t := Nat.le_add_left 1 _
  have htpos : 0 < (t:ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ht)
  have size : 2*L*N*Δ ≤ (t:ℝ)*ξ := by
    apply (div_le_iff₀ hξ).mp
    exact (Nat.le_ceil _).trans (by dsimp [t]; push_cast; linarith)
  have rate : 0 ≤ 1-1/L := sub_nonneg.mpr ((div_le_one hLp).mpr hL)
  obtain ⟨k,_,hk,_,steps⟩ := redrawCutoff (1-1/L) t rate (by linarith [one_div_pos.mpr hLp]) ht
  have rateId : (1-(1-1/L))⁻¹ = L := by simp [one_div]
  refine ⟨k, by simpa only [rateId] using steps, ?_⟩
  have decay : (1-1/L)^k*s*Δ ≤ ξ/(2*L*s) := by
    apply (le_div_iff₀ (by dsimp [s]; positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right hk (show 0 ≤ 2*L*N*Δ by positivity)
    have hsize : 1/(t:ℝ)*(2*L*N*Δ) ≤ ξ := by
      rw [one_div_mul_eq_div]
      exact (div_le_iff₀ htpos).mpr (by linarith)
    calc
      _ = (1-1/L)^k*(2*L*(s*s)*Δ) := by ring
      _ ≤ ξ := by rw [hs2]; exact hh.trans hsize
  have final := bound k decay (mul_le_mul_of_nonneg_left precision hs.le)
  let res := fun p' : Fin N → ℝ => fun v => p' v-localBudget M F p' v
  have regular := (balancedPriceRegularity (Fin N) E M F Δ hΔ hM hrow hcol hsec
    (x k) p (xp k) pp).2
  have rz : res p = fun _ => 0 := funext fun v => sub_eq_zero.mpr (bal v)
  change priceDistance (res (x k)) (res p) ≤ L * priceDistance (x k) p at regular
  rw [rz] at regular
  simp only [priceDistance,sub_zero] at regular
  have l1 : (∑ v, |res (x k) v|) ≤ s*Real.sqrt (∑ v, (res (x k) v)^2) := by
    simpa [s,sq_abs,nsmul_eq_mul] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin N => (1:ℝ)) (fun v => |res (x k) v|)
  exact l1.trans ((mul_le_mul_of_nonneg_left regular hs.le).trans (by
    simpa only [priceDistance, s, mul_assoc, mul_left_comm, mul_comm] using final))

#print axioms roundedPriceResidual
end
end RestlessMatchings
