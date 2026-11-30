import Statements.RedrawRuntimePricing
import Proofs.RedrawRuntimeSchedule
import Proofs.RationalPriceRun

namespace RestlessMatchings.RedrawRuntime
open MainRegret Prediction Planning BPM RedrawFit RedrawRegret CorrectedPricing
open scoped BigOperators

private theorem vertices_sum {m n : ℕ} (f : Fin (m+n) → ℚ) :
    ∑ v, f v = (∑ i, f (vertexNumber m n (.inl i))) + ∑ j, f (vertexNumber m n (.inr j)) := by
  rw [← Equiv.sum_comp (vertexNumber m n) f,Fintype.sum_sum_type]

private theorem edges_sum {m n : ℕ} (f : Fin (m*n) → ℚ) :
    ∑ e, f e = ∑ e : Edge m n, f (edgeNumber m n e) :=
  ((edgeNumber m n).sum_comp f).symm

private theorem endpoint {m n : ℕ} (p : Vector ℚ (m+n)) (e : Edge m n) :
    (∑ v, graphIncidence m n v (edgeNumber m n e)*p[v]) =
      p[vertexNumber m n (.inl e.1)] + p[vertexNumber m n (.inr e.2)] := by
  rw [vertices_sum]
  simp [graphIncidence,ite_mul]

private theorem graph_residual {m n : ℕ} (oracle : Fin (m*n) → ℚ → ℚ) (p : Vector ℚ (m+n)) :
    let l := fun i => p[vertexNumber m n (.inl i)]
    let r := fun j => p[vertexNumber m n (.inr j)]
    let w := fun (e : Edge m n) => oracle (edgeNumber m n e) (l e.1+r e.2)
    (∑ i : Fin (m+n), |p[i]-(priceBudgets (graphIncidence m n) oracle p)[i]|) =
      (∑ i, |l i-∑ e : Edge m n, (if e.1=i then w e else 0)|)+
        ∑ j, |r j-∑ e : Edge m n, (if e.2=j then w e else 0)| := by
  rw [vertices_sum]
  have expand (v : Fin (m+n)) : (priceBudgets (graphIncidence m n) oracle p)[v] =
      ∑ z, graphIncidence m n v z * oracle z (∑ i, graphIncidence m n i z*p[i]) := by
    simp [priceBudgets]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k hk <;>
    rw [expand,edges_sum] <;> simp_rw [endpoint] <;>
    simp only [graphIncidence,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,ite_mul,one_mul,zero_mul]

theorem fittedGraphPricing : FittedGraphPricing := by
  classical
  intro m n _ _ hmn s ρ p₀ fit r hr hρ hp D T hd ht solve
  choose K rew row floor age factors weights using fun e =>
    capped_representation_data (fit e) (fun i => (r e i:ℝ)) D hd hρ hp
  have unitReward (e) : UnitTest (K e).reward := by rw [rew e]; exact hr e
  choose F optimum using fun (e : Edge m n) (c : ℝ) =>
    local_optimum (K e) (max c 0) (le_max_right _ _) (unitReward e)
  have opt (e : Edge m n) (c : ℝ) (hc : 0 ≤ c) : (K e).Minimizes c (F e c) := by
    simpa [max_eq_left hc] using optimum e c
  let zsolver := fittedEdgeOracle solve
  have agree (j : Fin (m*n)) (q : ℚ) :
      (zsolver j q : ℝ) = F ((edgeNumber m n).symm j) q := by
    let e := (edgeNumber m n).symm j
    let c := max q 0
    let ans := solve e c (le_max_right _ _)
    let solved := BPMRuntime.solvedEdgeOfOutput (K e) (fittedPriceInput (fit e) (r e) D) c
      ans.point ans.multiplier (age e) (fun i => congrFun (rew e) i) (factors e) (weights e) ans.correct
    have h : (K e).Minimizes (c:ℝ) (F e q) := by
      simpa only [c,Rat.cast_max,Rat.cast_zero] using optimum e (q:ℝ)
    exact solved.optimal.unique h
  have deg (v : Fin (m+n)) : ∑ j, graphIncidence m n v j ≤ (n:ℚ) := by
    rw [edges_sum]
    rcases h : (vertexNumber m n).symm v with i | j
    · rw [Fintype.sum_prod_type_right]
      simp [graphIncidence,h]
    · rw [Fintype.sum_prod_type]
      simpa [graphIncidence,h] using (Nat.cast_le.mpr hmn : (m:ℚ) ≤ n)
  have two (j : Fin (m*n)) : ∑ v, graphIncidence m n v j = 2 := by
    rw [vertices_sum]; simp [graphIncidence]; norm_num
  have nonneg (v j) : 0 ≤ graphIncidence m n v j := by
    rcases h : (vertexNumber m n).symm v with i | j'
    <;> simp only [graphIncidence,h,Sum.elim_inl,Sum.elim_inr] <;> split <;> norm_num
  obtain ⟨p,success,balanced⟩ := rationalPriceRun (m+n) (m*n) n T (graphIncidence m n) zsolver
    (fun j => F ((edgeNumber m n).symm j)) (by have := NeZero.pos m; omega) ht nonneg deg two (by
      intro j c hc
      let e := (edgeNumber m n).symm j
      refine ⟨(opt e c hc).1.1,(opt e c hc).2 ⟨zero_le_one,fun _ => 0,?_⟩⟩
      intro i d hpos
      simp only [ThresholdData.slack,ThresholdData.drift,sub_self,mul_zero,
        Finset.sum_const_zero,sub_zero,mul_one]
      linarith [(unitReward e i).2,(show (1:ℝ) ≤ d by exact_mod_cast hpos)]) (by
      intro j a b ha hab
      let e := (edgeNumber m n).symm j
      exact price_slopes (K e) a b _ _ hab (opt e _ ha) (opt e _ (ha.trans hab))) agree
  have pp := priceRunNonnegative success
  let l := fun i => p[vertexNumber m n (.inl i)]
  let rr := fun j => p[vertexNumber m n (.inr j)]
  have cp (e : Edge m n) : 0 ≤ l e.1+rr e.2 := add_nonneg (pp _) (pp _)
  let final := fun (e : Edge m n) => solve e (l e.1+rr e.2) (cp e)
  have congrValue (a b : Edge m n) (p q : ℚ) (hp : 0 ≤ p) (hq : 0 ≤ q)
      (ab : a=b) (pq : p=q) : (solve a p hp).point none = (solve b q hq).point none := by
    subst b; subst q; rfl
  have value_eq (e : Edge m n) : zsolver (edgeNumber m n e) (l e.1+rr e.2) = (final e).point none := by
    exact congrValue _ _ _ _ _ _ ((edgeNumber m n).symm_apply_apply e) (max_eq_left (cp e))
  have res : residualNorm Prod.fst Prod.snd (fun e => ((final e).point none : ℝ))
      (fun i => (l i:ℝ)) (fun j => (rr j:ℝ)) ≤ (T:ℝ)⁻¹ := by
    rw [graph_residual] at balanced
    change (∑ i, |l i-∑ e : Edge m n, (if e.1=i then zsolver (edgeNumber m n e) (l e.1+rr e.2) else 0)|)+
      ∑ j, |rr j-∑ e : Edge m n, (if e.2=j then zsolver (edgeNumber m n e) (l e.1+rr e.2) else 0)| ≤ _ at balanced
    simp_rw [value_eq] at balanced
    have castBound := (Rat.cast_le (K:=ℝ)).mpr balanced
    simpa [residualNorm,vertexPrice,one_div, apply_ite Rat.cast] using castBound
  let out : FinalPriceOutputs s fit r D (T:ℝ)⁻¹ := ⟨l,rr,fun _ => pp _,fun _ => pp _,
    fun e => (final e).point,fun e => (final e).multiplier,fun e => (final e).correct,res⟩
  exact ⟨p,success,out,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

#print axioms fittedGraphPricing
end RestlessMatchings.RedrawRuntime
