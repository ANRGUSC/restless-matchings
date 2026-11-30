import Statements.RedrawScheduleRegret
import Proofs.GreedyFactor
import Proofs.DyadicPrices
import Mathlib.Algebra.BigOperators.Fin

namespace RestlessMatchings.RedrawRegret

open Prediction Planning BPM MainRegret
open scoped BigOperators

/-- Construct the real schedule from the paper's dyadic price iteration
and its normalized local LP optima, at positive absolute tolerance. -/
theorem dyadic_schedule {m n : ℕ} [NeZero m] (hmn : m ≤ n)
    {S D : Edge m n → Type} [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] [∀ e, Fintype (D e)]
    (K : (e : Edge m n) → ThresholdData (S e) (D e)) (ch : Channels (Edge m n) S)
    (H : Represents K ch) (p₀ ξ : ℝ) (hp : 0 < p₀) (hξ : 0 < ξ)
    (hentry : ∀ e i j, p₀ ≤ plannerEntry (K e) i 1 j) :
    ∃ f : FittedSchedule ch p₀ ξ, ∀ e, 0 < f.price.w e → ∀ x, 0 < f.price.factor e x 1 := by
  classical
  have hr (e : Edge m n) : UnitTest (K e).reward := fun i => by
    simpa only [H.reward] using ch.bounded e i
  choose F hF using fun (e : Edge m n) (c : ℝ) =>
    local_optimum (K e) (max c 0) (le_max_right _ _) (hr e)
  have hm (e : Edge m n) (c : ℝ) (hc : 0 ≤ c) : (K e).Minimizes c (F e c) := by
    simpa only [max_eq_left hc] using hF e c
  have unit (e : Edge m n) (c : ℝ) (hc : 0 ≤ c) : 0 ≤ F e c ∧ F e c ≤ 1 := by
    refine ⟨(hm e c hc).1.1, (hm e c hc).2 ⟨zero_le_one,fun _ => 0,?_⟩⟩
    intro i d hd
    simp only [ThresholdData.slack, ThresholdData.drift, sub_self, mul_zero,
      Finset.sum_const_zero, sub_zero, mul_one]
    linarith [(hr e i).2, (show (1:ℝ) ≤ d by exact_mod_cast hd)]
  let eqv : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  let M (v : Fin (m+n)) (e : Edge m n) : ℝ := Sum.elim
    (fun u => if e.1=u then 1 else 0) (fun u => if e.2=u then 1 else 0) (eqv.symm v)
  have total (g : Fin (m+n) → ℝ) : (∑ v, g v) =
      (∑ u, g (eqv (.inl u))) + ∑ v, g (eqv (.inr v)) := by
    rw [← Equiv.sum_comp eqv g, Fintype.sum_sum_type]
  have mpos (v : Fin (m+n)) (e : Edge m n) : 0 ≤ M v e := by
    rcases h : eqv.symm v with u | u <;> simp only [M,h,Sum.elim_inl,Sum.elim_inr]
      <;> split <;> norm_num
  have col (e : Edge m n) : ∑ v, M v e = 2 := by
    rw [total]
    simp [M]
    <;> norm_num
  have row (v : Fin (m+n)) : ∑ e, M v e ≤ (n:ℝ) := by
    rcases h : eqv.symm v with u | u
    · rw [Fintype.sum_prod_type_right (fun e : Fin m × Fin n => M v e)]
      simp [M,h]
    · rw [Fintype.sum_prod_type (fun e : Fin m × Fin n => M v e)]
      simpa [M,h] using (Nat.cast_le.mpr hmn : (m:ℝ) ≤ n)
  obtain ⟨repr,k,_,res⟩ := dyadicPrices (m+n) (Edge m n) M F n ξ
    (by have := NeZero.pos m; omega) (Nat.cast_nonneg _) hξ mpos row col unit
    (fun e a b ha hab => price_slopes (K e) a b _ _ hab (hm e a ha) (hm e b (ha.trans hab)))
  let p := roundedPrices M F (1+2*(n:ℝ)) (2^priceBits (1+2*(n:ℝ)) (m+n) ξ) k
  have ppos (v) : 0 ≤ p v := by
    obtain ⟨a,_,ha⟩ := repr k v
    change p v = _ at ha
    rw [ha]
    positivity
  let pL := fun u => p (eqv (.inl u))
  let pR := fun v => p (eqv (.inr v))
  have Hprice (e : Edge m n) : endpointPrice M p e = pL e.1 + pR e.2 := by
    unfold endpointPrice
    rw [total]
    simp [M,pL,pR,ite_mul]
  obtain ⟨q,R,hmin,hfeas,hfactor⟩ := local_rules_data K ch Prod.fst Prod.snd pL pR H
    (fun _ => ppos _) (fun _ => ppos _)
  have eqw (e : Edge m n) : F e (endpointPrice M p e) = q.w e := by
    rw [Hprice]
    exact (hm e _ (add_nonneg (ppos _) (ppos _))).unique (hmin e).1
  have hres : residualNorm Prod.fst Prod.snd q.w pL pR ≤ ξ := by
    change (∑ v, |p v - localBudget M F p v|) ≤ ξ at res
    rw [total] at res
    simpa only [residualNorm, localBudget, M, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      ite_mul, one_mul, zero_mul, eqw, vertexPrice, pL, pR] using res
  exact ⟨⟨q,pL,pR,greedySchedule q (by simpa using hmn),fun _ => ppos _,fun _ => ppos _,R,
    fun e hw => minimum_potential_span (K e) _ _ p₀ _ hp (hr e) hw (hmin e).1 (hfeas e)
      (R.v_nonneg e) (hmin e).2 (hentry e),hres⟩,fun e _ => hfactor e⟩

#print axioms dyadic_schedule
end RestlessMatchings.RedrawRegret
