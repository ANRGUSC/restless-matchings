import Statements.Balance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RestlessMatchings

open scoped BigOperators

private theorem secant (F : ℝ → ℝ)
    (h : ∀ a b, 0 ≤ a → a ≤ b → 0 ≤ F a - F b ∧ F a - F b ≤ b-a)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ F a - F b = -s * (a-b) := by
  have asc (p q : ℝ) (hp : 0 ≤ p) (hpq : p < q) :
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ F p - F q = -s * (p-q) := by
    obtain ⟨hlo,hhi⟩ := h p q hp hpq.le
    have hgap := sub_pos.mpr hpq
    refine ⟨(F p - F q) / (q-p), div_nonneg hlo hgap.le,
      (div_le_one hgap).mpr hhi, ?_⟩
    field_simp [hgap.ne'] <;> ring
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact asc a b ha hab
  · exact ⟨0, le_rfl, zero_le_one, by ring⟩
  · obtain ⟨s, h₁,h₂,h₃⟩ := asc b a hb hba
    exact ⟨s,h₁,h₂,by linarith⟩

private theorem weighted_sq {I : Type*} [Fintype I]
    (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * f i)^2 ≤ (∑ i, w i) * ∑ i, w i * (f i)^2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * f i)
  have id (i : I) : Real.sqrt (w i) * (Real.sqrt (w i) * f i) = w i * f i := by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  simpa only [id, mul_pow, Real.sq_sqrt (hw _)] using hcs

private theorem incidence_energy {V E : Type*} [Fintype V] [Fintype E]
    (M : V → E → ℝ) (s : E → ℝ) (x : V → ℝ) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hM : ∀ v e, 0 ≤ M v e) (hrow : ∀ v, ∑ e, M v e ≤ Δ)
    (hcol : ∀ e, ∑ v, M v e = 2) (hs : ∀ e, 0 ≤ s e) (hs' : ∀ e, s e ≤ 1) :
    let y := endpointPrice M x
    let z := fun v => ∑ e, M v e * (s e * y e)
    (∑ v, x v * z v) = ∑ e, s e * (y e)^2 ∧
    (∑ v, (z v)^2) ≤ 2 * Δ * ∑ e, s e * (y e)^2 := by
  let y := endpointPrice M x
  let z := fun v => ∑ e, M v e * (s e * y e)
  change (∑ v, x v * z v) = _ ∧ (∑ v, (z v)^2) ≤ _
  constructor
  · calc
      _ = ∑ v, ∑ e, (M v e * x v) * (s e * y e) := by
        apply Finset.sum_congr rfl
        intro v _
        dsimp [z]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = ∑ e, s e * (y e)^2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_mul]
        change y e * (s e * y e) = _
        ring
  · have hper (v : V) : (z v)^2 ≤ Δ * ∑ e, M v e * (s e * y e)^2 :=
      (weighted_sq (M v) (fun e => s e * y e) (hM v)).trans
        (mul_le_mul_of_nonneg_right (hrow v)
          (Finset.sum_nonneg fun e _ => mul_nonneg (hM v e) (sq_nonneg _)))
    have he (e : E) : (s e * y e)^2 ≤ s e * (y e)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (hs e) (sub_nonneg.mpr (hs' e))])
        (sq_nonneg _)
    calc
      _ ≤ ∑ v, Δ * ∑ e, M v e * (s e * y e)^2 := Finset.sum_le_sum fun v _ => hper v
      _ = Δ * ∑ e, 2 * (s e * y e)^2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_mul, hcol]
      _ ≤ Δ * ∑ e, 2 * (s e * (y e)^2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum
          fun e _ => mul_le_mul_of_nonneg_left (he e) (by norm_num)) hΔ
      _ = _ := by rw [← Finset.mul_sum]; ring

private theorem price_secants {V E : Type} [Fintype V] [Fintype E] (M : V → E → ℝ)
    (F : E → ℝ → ℝ) (hM : ∀ v e, 0 ≤ M v e)
    (hF : ∀ e a b, 0 ≤ a → a ≤ b → 0 ≤ F e a - F e b ∧ F e a - F e b ≤ b-a)
    (prices otherPrices : V → ℝ) (hPrices : ∀ v, 0 ≤ prices v) (hOtherPrices : ∀ v, 0 ≤ otherPrices v) :
    ∃ s : E → ℝ, (∀ e, 0 ≤ s e) ∧ (∀ e, s e ≤ 1) ∧
      ∀ v, localBudget M F prices v - localBudget M F otherPrices v =
        -(∑ e, M v e * (s e * endpointPrice M (fun u => prices u - otherPrices u) e)) := by
  let x := fun v => prices v - otherPrices v
  let y := endpointPrice M x
  have hn (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (e : E) : 0 ≤ endpointPrice M p e :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hM v e) (hp v)
  choose s hs hs' hslope using fun e => secant (F e) (hF e) (endpointPrice M prices e)
    (endpointPrice M otherPrices e) (hn prices hPrices e) (hn otherPrices hOtherPrices e)
  let z := fun v => ∑ e, M v e * (s e * y e)
  have hy (e : E) : endpointPrice M prices e - endpointPrice M otherPrices e = y e := by
    simp [y,x,endpointPrice,mul_sub,Finset.sum_sub_distrib]
  have hz (v : V) : localBudget M F prices v - localBudget M F otherPrices v = -z v := by
    unfold localBudget
    rw [← Finset.sum_sub_distrib]
    dsimp only [z]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← mul_sub, hslope, hy]
    ring
  exact ⟨s,hs,hs',hz⟩

theorem balancedPriceContraction : BalancedPriceContraction := by
  intro V E _ _ M F Δ hΔ hM hrow hcol hF prices otherPrices hPrices hOtherPrices
  let L := 1 + 2*Δ
  have hL : 0 < L := by dsimp [L]; linarith
  let x := fun v => prices v - otherPrices v
  let y := endpointPrice M x
  obtain ⟨s,hs,hs',hz⟩ := price_secants M F hM hF prices otherPrices hPrices hOtherPrices
  let z := fun v => ∑ e, M v e * (s e * y e)
  change ∀ v, localBudget M F prices v - localBudget M F otherPrices v = -z v at hz
  obtain ⟨henergy, hsq⟩ := incidence_energy M s x Δ hΔ hM hrow hcol hs hs'
  change (∑ v, x v * z v) = ∑ e, s e * (y e)^2 at henergy
  change (∑ v, (z v)^2) ≤ 2 * Δ * ∑ e, s e * (y e)^2 at hsq
  let C := L - 1
  have hC : C = 2*Δ := by dsimp [C,L]; ring
  have henergypos : 0 ≤ ∑ e, s e * (y e)^2 :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hs e) (sq_nonneg _)
  have hlin : (∑ v, (C * x v - z v)^2) ≤ C^2 * ∑ v, (x v)^2 := by
    have he (v : V) : (C * x v - z v)^2 =
        C^2 * (x v)^2 - (2*C) * (x v * z v) + (z v)^2 := by ring
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [henergy, hC]
    nlinarith [mul_nonneg hΔ henergypos]
  have hpoint (v : V) : (priceStep M F L prices v - priceStep M F L otherPrices v)^2 ≤
      (C * x v - z v)^2 / L^2 := by
    let a := prices v - (prices v - localBudget M F prices v) / L
    let b := otherPrices v - (otherPrices v - localBudget M F otherPrices v) / L
    have hdiff : a - b = (C * x v - z v)/L := by
      change (prices v - (prices v - localBudget M F prices v) / L) -
        (otherPrices v - (otherPrices v - localBudget M F otherPrices v) / L) =
        ((L-1) * (prices v - otherPrices v) - z v)/L
      field_simp [hL.ne']
      linarith [hz v]
    change (max a 0 - max b 0)^2 ≤ _
    have h := abs_max_sub_max_le_abs a b 0
    calc
      _ ≤ (a-b)^2 := by simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h
      _ = _ := by rw [hdiff, div_pow]
  have htotal : (∑ v, (priceStep M F L prices v - priceStep M F L otherPrices v)^2) ≤
      (C/L)^2 * ∑ v, (x v)^2 := by
    calc
      _ ≤ ∑ v, (C * x v - z v)^2 / L^2 := Finset.sum_le_sum fun v _ => hpoint v
      _ ≤ (C^2 * ∑ v, (x v)^2)/L^2 := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right hlin (sq_nonneg _)
      _ = _ := by rw [div_pow]; ring
  have hratio : C/L = 1 - 1/L := by dsimp only [C]; field_simp [hL.ne']
  have hnonneg : 0 ≤ C/L := div_nonneg (by rw [hC]; linarith) hL.le
  change Real.sqrt _ ≤ (1 - 1/L) * Real.sqrt (∑ v, (x v)^2)
  calc
    _ ≤ _ := Real.sqrt_le_sqrt htotal
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnonneg, hratio]

#print axioms balancedPriceContraction

theorem balancedPriceRegularity : BalancedPriceRegularity := by
  intro V E _ _ M F Δ hΔ hM hrow hcol hF prices otherPrices hPrices hOtherPrices
  let x := fun v => prices v - otherPrices v
  let y := endpointPrice M x
  let r := fun (p : V → ℝ) v => p v - localBudget M F p v
  obtain ⟨s,hs,hs',hz⟩ := price_secants M F hM hF prices otherPrices hPrices hOtherPrices
  let z := fun v => ∑ e, M v e * (s e * y e)
  change ∀ v, localBudget M F prices v - localBudget M F otherPrices v = -z v at hz
  obtain ⟨hdot, hsq⟩ := incidence_energy M s x Δ hΔ hM hrow hcol hs hs'
  let B := ∑ e, s e * (y e)^2
  change (∑ v, x v * z v) = B at hdot
  change (∑ v, (z v)^2) ≤ 2*Δ*B at hsq
  have hB : 0 ≤ B := Finset.sum_nonneg fun e _ => mul_nonneg (hs e) (sq_nonneg _)
  have he (e : E) : (y e)^2 ≤ 2 * ∑ v, M v e * (x v)^2 := by
    simpa only [y, endpointPrice, hcol] using weighted_sq (fun v => M v e) x (fun v => hM v e)
  have hupper : B ≤ 2*Δ*∑ v, (x v)^2 := by
    calc
      _ ≤ ∑ e, 2 * ∑ v, M v e * (x v)^2 := Finset.sum_le_sum fun e _ =>
        ((mul_le_mul_of_nonneg_right (hs' e) (sq_nonneg (y e))).trans
          (by simpa using he e))
      _ = 2 * ∑ v, (∑ e, M v e) * (x v)^2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.sum_mul]
      _ ≤ 2 * ∑ v, Δ * (x v)^2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hrow v) (sq_nonneg _))
        (by norm_num)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hr (v : V) : r prices v - r otherPrices v = x v + z v := by
    dsimp only [r,x]
    linarith [hz v]
  change (∑ v, (x v)^2) ≤ ∑ v, x v * (r prices v - r otherPrices v) ∧
    priceDistance (r prices) (r otherPrices) ≤ (1+2*Δ) * priceDistance prices otherPrices
  constructor
  · simp_rw [hr, mul_add, ← sq, Finset.sum_add_distrib, hdot]
    linarith
  · have hid (v : V) : (r prices v - r otherPrices v)^2 =
        (x v)^2 + 2*(x v * z v) + (z v)^2 := by rw [hr]; ring
    have hnorm : (∑ v, (r prices v - r otherPrices v)^2) ≤
        (1+2*Δ)^2 * ∑ v, (x v)^2 := by
      simp_rw [hid,Finset.sum_add_distrib, ← Finset.mul_sum, hdot]
      nlinarith [mul_le_mul_of_nonneg_left hupper hΔ]
    calc
      _ ≤ _ := Real.sqrt_le_sqrt hnorm
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith : 0 ≤ 1+2*Δ)]; rfl

#print axioms balancedPriceRegularity

end RestlessMatchings
