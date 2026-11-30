import Statements.GreedyFactor
import Proofs.PlannerConstruction
import Proofs.BalanceExistence
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

namespace RestlessMatchings.Planning.BPM
open scoped BigOperators
open RestlessMatchings.Prediction

/-- Comparing feasible dual rows at two prices gives the Lipschitz bound
directly for the optimized time price, with no identification of primal
and dual values required. -/
theorem price_slopes {S D : Type} [Fintype S] (K : ThresholdData S D)
    (a b u v : ℝ) (hab : a ≤ b) (hu : K.Minimizes a u) (hv : K.Minimizes b v) :
    0 ≤ u-v ∧ u-v ≤ b-a := by
  obtain ⟨x,hx⟩ := hu.1.2
  obtain ⟨y,hy⟩ := hv.1.2
  have h₁ : v ≤ u := by
    apply hv.2
    refine ⟨hu.1.1, x, ?_⟩
    intro i n hn
    have h := hx i n hn
    unfold ThresholdData.slack at h ⊢
    linarith
  have h₂ : u ≤ v + (b-a) := by
    apply hu.2
    refine ⟨add_nonneg hv.1.1 (sub_nonneg.mpr hab), y, ?_⟩
    intro i n hn
    have h := hy i n hn
    have htime := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by exact_mod_cast hn)
      (sub_nonneg.mpr hab)
    unfold ThresholdData.slack at h ⊢
    linarith
  constructor <;> linarith

theorem balanced_planner : BalancedPlannerStatement := by
  classical
  intro U V E _ _ _ _ _ S D _ _ _ _ K ch left right H
  have vals (e : E) (c : ℝ) := local_optimum (K e) (max c 0) (le_max_right _ _)
    (show UnitTest (K e).reward from fun i => by simpa only [H.reward] using ch.bounded e i)
  choose F hF using vals
  have hmin (e : E) (c : ℝ) (hc : 0 ≤ c) : (K e).Minimizes c (F e c) := by
    simpa only [max_eq_left hc] using hF e c
  let M : U ⊕ V → E → ℝ := Sum.elim (fun u e => if left e = u then 1 else 0)
    (fun v e => if right e = v then 1 else 0)
  have mrange (v : U ⊕ V) (e : E) : 0 ≤ M v e ∧ M v e ≤ 1 := by
    cases v <;> simp only [M, Sum.elim_inl, Sum.elim_inr] <;> split <;> norm_num
  have row (v : U ⊕ V) : (∑ e, M v e) ≤ (Fintype.card E : ℝ) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun e _ => (mrange v e).2)
  have col (e : E) : ∑ v, M v e = 2 := by
    rw [Fintype.sum_sum_type]
    simp [M]
    <;> norm_num
  obtain ⟨p,⟨hpos,hbal⟩,_⟩ := RestlessMatchings.balancedPriceExistence (U ⊕ V) E M F
    (Fintype.card E) (by positivity) (fun v e => (mrange v e).1) row col
    (fun e c hc => (hmin e c hc).1.1)
    (fun e a b ha hab => price_slopes (K e) a b _ _ hab (hmin e a ha) (hmin e b (ha.trans hab)))
  let pL := fun u => p (.inl u)
  let pR := fun v => p (.inr v)
  have hprice (e : E) : endpointPrice M p e = pL (left e) + pR (right e) := by
    simp [endpointPrice, Fintype.sum_sum_type, M, pL, pR, ite_mul]
  obtain ⟨q,R,hq⟩ := local_rules_exist K ch left right pL pR H
    (fun u => hpos (.inl u)) (fun v => hpos (.inr v))
  have eqw (e : E) : F e (endpointPrice M p e) = q.w e := by
    rw [hprice]
    exact (hmin e _ (add_nonneg (hpos _) (hpos _))).unique (hq e).1
  have hl (u : U) : pL u = vertexPrice left q.w u := by
    simpa only [localBudget, M, Sum.elim_inl, eqw, ite_mul, one_mul, zero_mul, vertexPrice, pL]
      using hbal (.inl u)
  have hr (v : V) : pR v = vertexPrice right q.w v := by
    simpa only [localBudget, M, Sum.elim_inr, eqw, ite_mul, one_mul, zero_mul, vertexPrice, pR]
      using hbal (.inr v)
  exact ⟨pL, pR, q, fun u => hpos _, fun v => hpos _, R, hq, by simp [residualNorm,hl,hr]⟩

theorem greedy_factor : GreedyFactorStatement := by
  intro U V A _ _ _ _ S D _ _ _ _ K ch acts hcard H hacts
  obtain ⟨pL,pR,p,hL,hR,R,_,res⟩ := balanced_planner K ch Prod.fst Prod.snd H
  let s := greedySchedule p hcard
  refine ⟨pL,pR,p,s,R,res,?_,?_⟩
  · intro y
    exact ⟨rfl, rfl, (complete_padding hcard (s.choose y) (s.maximal y).2.1).2.2⟩
  · have h := scheduler_factor ch acts Prod.fst Prod.snd p pL pR s 0 0 hacts hL hR R
      le_rfl (by norm_num) (by simp only [res, zero_mul, le_refl])
    simpa only [add_zero] using h

#print axioms balanced_planner
#print axioms greedy_factor

theorem greedy_approximation : GreedyApproximationStatement := by
  intro U V A _ _ _ _ S D _ _ _ _ K ch acts pL pR hcard H hacts hL hR
  obtain ⟨p,R,hmin⟩ := local_rules_exist K ch Prod.fst Prod.snd pL pR H hL hR
  let s := greedySchedule p hcard
  refine ⟨p,s,hmin,R,?_,?_⟩
  · intro y
    exact ⟨rfl,rfl,(complete_padding hcard (s.choose y) (s.maximal y).2.1).2.2⟩
  · intro ε η
    exact scheduler_factor ch acts Prod.fst Prod.snd p pL pR s ε η hacts hL hR R

#print axioms greedy_approximation

end RestlessMatchings.Planning.BPM
