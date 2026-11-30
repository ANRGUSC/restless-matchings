import Statements.PhysicalPadding
import Mathlib.Tactic.Linarith

namespace RestlessMatchings.PhysicalPadding
open scoped BigOperators
noncomputable section
variable {E Z A : Type} {S : E → Type} [Fintype E] [DecidableEq E]
variable [∀ e, Fintype (S e)] [∀ e, DecidableEq (S e)] [Fintype A]

/-- Product factorization of the joint event "this retained vector was read"
and the full hidden state. It holds for every observation, including those
with zero probability, so the proof never divides by an observation mass. -/
theorem filter_event (μ : Weights S) (M : Finset E) (o : Obs S M) (x : State S) :
    (if read M x = o then joint μ x else 0) = observed μ M o * joint (posterior μ M o) x := by
  classical
  by_cases h : read M x = o
  · rw [if_pos h]
    unfold joint observed
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e∈M
    · have hx : x e = o ⟨e,he⟩ := congrFun h ⟨e,he⟩
      simp [posterior,he,hx]
    · simp [posterior,he]
  · have bad : ∃ i : M, x i ≠ o i := by
      by_contra! hall
      exact h (funext hall)
    obtain ⟨i,hi⟩ := bad
    have zero : joint (posterior μ M o) x = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i.val)
      simp [posterior,i.property,hi]
    simp [h,zero]

private theorem tick_joint (P : (e : E) → S e → S e → ℝ) (μ : Weights S) (y : State S) :
    (∑ x : State S, joint μ x * joint (fun e => P e (x e)) y) = joint (tick P μ) y := by
  simp only [joint,tick,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun e s => μ e s * P e s (y e))).symm

private theorem tick_mean (P : (e : E) → S e → S e → ℝ) (μ : Weights S) (g : State S → ℝ) :
    productMean μ (fun x => productMean (fun e => P e (x e)) g) = productMean (tick P μ) g := by
  unfold productMean
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_mul,tick_joint]

private theorem condition_mean (μ : Weights S) (M : Finset E) (f : Obs S M → State S → ℝ) :
    productMean μ (fun x => f (read M x) x) =
      ∑ o : Obs S M, observed μ M o * productMean (posterior μ M o) (f o) := by
  classical
  unfold productMean
  simp_rw [Finset.mul_sum,← mul_assoc,← filter_event]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

set_option maxHeartbeats 800000 in
private theorem marginal (μ : Weights S) (mass : ∀ e, ∑ s, μ e s = 1) (i : E) (f : S i → ℝ) :
    productMean μ (fun x => f (x i)) = ∑ s, μ i s * f s := by
  let t : (e : E) → S e → ℝ := fun e x => if h : e=i then f (h ▸ x) else 1
  have htest (x : State S) : (∏ e, t e (x e)) = f (x i) := by
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj => by simp [t,hj])]
    simp [t]
  calc
    _ = ∑ x : State S, ∏ e, μ e (x e) * t e (x e) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.prod_mul_distrib,htest]
      rfl
    _ = ∏ e, ∑ s, μ e s*t e s :=
      (Fintype.prod_sum (fun (e : E) (s : S e) => μ e s * t e s)).symm
    _ = _ := by
      rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => by simp [t,hj,mass])]
      simp [t]

private theorem reward_mean (μ : Weights S) (mass : ∀ e, ∑ s, μ e s = 1) (M : Finset E)
    (r : Weights S) : productMean μ (fun x => ∑ e ∈ M, r e (x e)) = ∑ e ∈ M, ∑ s, μ e s*r e s := by
  unfold productMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun e _ => marginal μ mass e (r e))

private theorem next_mass (P : (e : E) → S e → S e → ℝ) (hP : ∀ e x, ∑ y, P e x y = 1)
    (μ : Weights S) (hm : ∀ e, ∑ s, μ e s = 1) (M : Finset E) (o : Obs S M) (e : E) :
    ∑ y, tick P (posterior μ M o) e y = 1 := by
  unfold tick
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,hP,mul_one]
  by_cases he : e∈M <;> simp [posterior,he,hm]

theorem filter_history (P : (e : E) → S e → S e → ℝ) (hP : ∀ e x, ∑ y, P e x y = 1)
    (c : Controller E S Z A) (r : Weights S) (charge : Z → A → Finset E) (v : Z → State S → ℝ)
    (n : ℕ) (z : Z) (μ : Weights S) (hm : ∀ e, ∑ x, μ e x = 1) :
    productMean μ (physical P c r charge v n z) = filtered P c r charge v n z μ := by
  induction n generalizing z μ with
  | zero => rfl
  | succ n ih =>
    change (∑ x : State S, joint μ x * ∑ a, c.policy z a *
      ((∑ e ∈ charge z a, r e (x e)) + productMean (fun e => P e (x e))
        (physical P c r charge v n (c.update z a (read (c.retained z a) x))))) = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    let M := c.retained z a
    let g := fun o : Obs S M => physical P c r charge v n (c.update z a o)
    change (∑ x : State S, joint μ x * (c.policy z a * ((∑ e ∈ charge z a, r e (x e)) +
      productMean (fun e => P e (x e)) (g (read M x))))) = _
    simp_rw [mul_left_comm (joint μ _) (c.policy z a),← Finset.mul_sum]
    congr 1
    simp_rw [mul_add,Finset.sum_add_distrib]
    apply congrArg₂ (·+·) (reward_mean μ hm (charge z a) r)
    change productMean μ (fun x => productMean (fun e => P e (x e)) (g (read M x))) = _
    rw [condition_mean μ M (fun o x => productMean (fun e => P e (x e)) (g o))]
    apply Finset.sum_congr rfl
    intro o _
    rw [tick_mean]
    exact congrArg (observed μ M o * ·) (ih _ _ (next_mass P hP μ hm M o))

private theorem physical_reward_le (P : (e : E) → S e → S e → ℝ) (nn : ∀ e x y, 0 ≤ P e x y)
    (c : Controller E S Z A) (r : Weights S) (hr : ∀ e x, 0 ≤ r e x) (v : Z → State S → ℝ)
    (n : ℕ) (z : Z) (x : State S) :
    physical P c r c.retained v n z x ≤ physical P c r c.padded v n z x := by
  induction n generalizing z x with
  | zero => exact le_rfl
  | succ n ih =>
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (c.nonneg z a)
    apply add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (c.contains z a) (fun e _ _ => hr e (x e)))
    apply Finset.sum_le_sum
    intro y _
    exact mul_le_mul_of_nonneg_left (ih _ y) (Finset.prod_nonneg (fun e _ => nn e (x e) (y e)))

theorem physicalPaddingEquivalence : PhysicalPaddingEquivalence := by
  intro E Z A S _ _ _ _ _ P nn hP c μ hn hm r n z v
  refine ⟨fun charge => filter_history P hP c r charge v n z μ hm,fun hr => ?_⟩
  rw [← filter_history P hP c r c.retained v n z μ hm]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (physical_reward_le P nn c r hr v n z x) (Finset.prod_nonneg (fun e _ => hn e (x e)))

#print axioms physicalPaddingEquivalence

/-- Each filter step computes exactly the next transition-matrix power at
the updated information label. Padding alone never resets the stored age. -/
theorem tick_ageBeliefs (P : (e : E) → Matrix (S e) (S e) ℝ) (prior : Weights S)
    (z : (e : E) → MainRegret.Label (S e)) (M : Finset E) (o : Obs S M) :
    tick P (posterior (ageBeliefs P prior z) M o) = ageBeliefs P prior (updateAge M o z) := by
  funext e y
  by_cases he : e∈M
  · simp [tick,posterior,ageBeliefs,updateAge,he,ite_mul]
  · cases hz : z e with
    | seen s n => simp [tick,posterior,ageBeliefs,updateAge,he,hz,pow_succ,Matrix.mul_apply]
    | unseen n =>
      simp only [tick,posterior,dif_neg he,ageBeliefs,updateAge,hz,pow_succ,Matrix.mul_apply]
      simp_rw [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm

#print axioms tick_ageBeliefs
end
end RestlessMatchings.PhysicalPadding
