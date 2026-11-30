import Statements.RedrawPlanner
import Proofs.DyadicSchedule

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM
open scoped BigOperators

theorem capped_representation_data {S : Type} [Fintype S] [DecidableEq S]
    {ρ p₀ : ℚ} (fit : RedrawFit.Fit S ρ p₀) (r : S → ℝ) (c : ℕ)
    (hc : 1 ≤ c) (hρ : ρ < 1) (hp₀ : 0 < p₀) :
    ∃ K : ThresholdData S (Fin c), K.reward = r ∧
      (∀ i n f, (predict fit.law (Law.point i) (min n c)).mean f = ∑ j, plannerEntry K i n j*f j) ∧
      (∀ i j, (p₀:ℝ) ≤ plannerEntry K i 1 j) ∧
      K.age = (fun d => d.val+1) ∧
      (∀ i d, K.factor i (K.age d) = ((1-fit.persistence^(d.val+1) : ℚ) : ℝ)) ∧
      ∀ i j, K.weight i j = ((fit.weights j/(1-fit.persistence) : ℚ) : ℝ) := by
  classical
  let t : ℝ := fit.persistence
  let ω : S → ℝ := fun j => fit.weights j
  let π : S → ℝ := fun j => ω j/(1-t)
  have ht : 0 ≤ t := fit.regular.1
  have ht1 : t < 1 := fit.regular.2.1.trans_lt (by exact_mod_cast hρ)
  have hπ (j : S) : 0 ≤ π j := div_nonneg (fit.regular.2.2.1 j) (sub_nonneg.mpr ht1.le)
  have weight (j : S) : (1-t)*π j = ω j := by
    dsimp [π]; field_simp [ne_of_gt (sub_pos.mpr ht1)]
  have mass : (∑ j, π j) = 1 := by
    simp only [π, ← Finset.sum_div, show ∑ j, ω j = 1-t from fit.regular.2.2.2.1]
    exact div_self (sub_ne_zero.mpr (ne_of_gt ht1))
  let fac := fun n : ℕ => 1-t^(min n c)
  let K : ThresholdData S (Fin c) := {
    age := fun d => d.val+1, first := ⟨0,by omega⟩, first_age := rfl, age_pos := fun _ => by omega
    reward := r, factor := fun _ => fac, factor_pos := fun _ => by
      simpa [fac, min_eq_left hc] using sub_pos.mpr ht1
    factor_mono := fun _ a _ b _ hab => sub_le_sub_left
      (pow_le_pow_of_le_one ht ht1.le (min_le_min_right c hab)) 1
    weight := fun _ => π, weight_nonneg := fun _ => hπ
    connected := fun i j => by
      by_cases he : i=j
      · subst j; exact Relation.ReflTransGen.refl
      · apply Relation.ReflTransGen.single
        have floor := fit.regular.2.2.2.2 i j
        simp only [RedrawFit.entry,if_neg he,zero_add] at floor
        exact div_pos (lt_of_lt_of_le (by exact_mod_cast hp₀) floor) (sub_pos.mpr ht1)
    endpoints := fun i n hn => by
      let d : Fin c := ⟨min n c-1,by omega⟩
      have hd : d.val+1 = min n c := by dsimp [d]; omega
      refine ⟨d,d,0,le_rfl,zero_le_one,?_,?_⟩
      · simpa [hd] using (Nat.cast_le.mpr (min_le_left n c) : ((min n c : ℕ):ℝ) ≤ n)
      · simp [hd, fac] }
  have exc (i : S) : (∑ j, if i=j then 0 else π j) = 1-π i := by
    have h (j : S) : (if i=j then 0 else π j) = π j-(if i=j then π j else 0) := by
      split <;> simp_all
    simp_rw [h]
    simp [Finset.sum_sub_distrib,mass]
  have entry (i : S) (n : ℕ) (j : S) : plannerEntry K i n j =
      (if i=j then t^(min n c) else 0) + (1-t^(min n c))*π j := by
    change (if i=j then 1-fac n*(∑ k, if i=k then 0 else π k) else fac n*π j) = _
    rw [exc]
    by_cases he : i=j <;> simp only [he, if_true, if_false, fac, zero_add] <;> ring
  have onestep (i : S) (f : S → ℝ) : (fit.law i).mean f =
      t*f i + (1-t)*(∑ j, π j*f j) := by
    change ∑ j, ((if i=j then t else 0)+ω j)*f j = _
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.mul_sum, ← mul_assoc, weight]
  have powers (i : S) (n : ℕ) (f : S → ℝ) : (predict fit.law (Law.point i) n).mean f =
      t^n*f i + (1-t^n)*(∑ j, π j*f j) := by
    induction n with
    | zero => simp [predict,Law.point]
    | succ n ih =>
      change (predict fit.law (Law.point i) n).mean (fun j => (fit.law j).mean f) = _
      simp only [onestep,Law.add,Law.scale,Law.constant,ih,pow_succ]
      ring
  refine ⟨K,rfl,?_,?_,rfl,?_,?_⟩
  · intro i n f
    rw [powers]
    simp only [entry,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,Finset.mul_sum,mul_assoc]
  · intro i j
    have h := fit.regular.2.2.2.2 i j
    simpa only [entry,min_eq_left hc,pow_one,weight,RedrawFit.entry] using h
  · intro i d
    have age : d.val+1 ≤ c := d.isLt
    simp [K,fac,t,min_eq_left age]
  · intro i j
    simp [K,π,ω,t]

theorem dyadic_fitted_schedule : FittedPlannerExistence := by
  intro m n _ _ hmn S _ _ _ ρ p₀ fit r hr c hc hρ hp ξ hξ
  choose K hrew hrow floor _ _ _ using fun e => capped_representation_data (fit e) (r e) c hc hρ hp
  let ch := fittedChannels (fun e => (fit e).law) r hr c
  exact dyadic_schedule hmn K ch ⟨fun e i => congrFun (hrew e) i,fun e i n _ => hrow e i n⟩
    p₀ ξ (by exact_mod_cast hp) hξ floor

#print axioms dyadic_fitted_schedule
end RestlessMatchings.RedrawRegret
