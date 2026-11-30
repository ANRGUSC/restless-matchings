import Statements.BPMRuntimeGraphPrice
import Proofs.BPMRuntimeOutput
import Proofs.ExactPriceRun
import Proofs.RepresentedPriceRecovery

namespace RestlessMatchings.Planning.BPMRuntime
open BPM CorrectedPricing Matrix
open scoped BigOperators

theorem transitionEntry_cast {s d K} (data : @RationalEndpoints s d K) (i) (t) (j) :
    (transitionEntry data.model i t j : ℝ) = plannerEntry K i (K.age t) j := by
  unfold transitionEntry plannerEntry
  split_ifs
  · rw [data.factors]
    push_cast
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : i=k <;> simp [h,data.weights]
  · simp [data.factors,data.weights]

theorem GraphAnswer_min {s d K} (data : @RationalEndpoints s d K) (c : ℚ)
    (answer : PriceAnswer data.model c) : K.Minimizes c (answer.x none:ℝ) :=
  (solvedEdgeOfOutput K data.model c answer.x answer.y data.age data.rewards data.factors
    data.weights answer.correct).optimal

theorem graphPriceWithBound : GraphPriceWithBound := by
  classical
  intro n e s d K ch data M solve H entries columns J cap
  by_cases hn : n=0
  · subst n
    refine ⟨fun _ => 0,?_,?_,fun i => i.elim0,fun i => i.elim0⟩ <;> simp [graphExactPriceVector]
  have values (j : Fin e) (c : ℝ) := local_optimum (K j) (max c 0) (le_max_right _ _)
    (show Prediction.UnitTest (K j).reward by
      intro i; simpa only [H.reward] using ch.bounded j i)
  choose F IF using values
  have opt (j : Fin e) {c : ℝ} (hc : 0 ≤ c) : (K j).Minimizes c (F j c) := by
    simpa only [max_eq_left hc] using IF j c
  have bounded (j : Fin e) (c : ℝ) (hc : 0 ≤ c) : 0 ≤ F j c ∧ F j c ≤ 1 := by
    refine ⟨(opt j hc).1.1,(opt j hc).2 ⟨zero_le_one,fun _ => 0,?_⟩⟩
    intro i n hn
    have br := (ch.bounded j i).2
    have htime : (1:ℝ) ≤ n := by exact_mod_cast hn
    simp only [ThresholdData.slack,ThresholdData.drift,sub_self,mul_zero,Finset.sum_const_zero,
      mul_one,sub_zero,H.reward]
    linarith
  have lip (j : Fin e) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :=
    price_slopes (K j) a b _ _ hab (opt j ha) (opt j (ha.trans hab))
  have oracle (j : Fin e) (c : ℚ) : ((priceAnswerValue solve j c):ℝ) = F j c := by
    have good := GraphAnswer_min (data j) (max c 0) (solve j _ (le_max_right _ _))
    apply good.unique
    change (K j).Minimizes ((max c 0 : ℚ):ℝ) (F j (c:ℝ))
    rw [Rat.cast_max,Rat.cast_zero]
    exact IF j (c:ℝ)
  let m := M.map (Int.cast : ℤ → ℝ)
  have degree (i : Fin n) : ∑ j, M i j ≤ (e : ℤ) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (entries i j).2)
  have nonneg (i j) : 0 ≤ m i j := by
    dsimp only [m,Matrix.map_apply]; exact_mod_cast (entries i j).1
  have deg (i) : ∑ j, m i j ≤ (e:ℝ) := by
    dsimp only [m,Matrix.map_apply]; exact_mod_cast degree i
  have col (j) : ∑ i, m i j = (2:ℝ) := by
    dsimp only [m,Matrix.map_apply]; exact_mod_cast columns j
  obtain ⟨p,⟨hp,balance⟩,_⟩ := balancedPriceExistence (Fin n) (Fin e) m F e (Nat.cast_nonneg _)
    nonneg deg col (fun j c hc => (bounded j c hc).1) lip
  let w := fun j => F j (endpointPrice m p j)
  have positiveCost (j) : 0 ≤ endpointPrice m p j :=
    Finset.sum_nonneg fun v _ => mul_nonneg (nonneg v j) (hp v)
  have recovery := representedPriceRecovery n e e M _ _ K ch
    (fun j => transitionEntry (data j).model) (fun j => (data j).model.reward) H
    (fun j => transitionEntry_cast (data j)) (fun j i => ((data j).rewards i).symm)
    entries degree p w hp balance (fun j => opt j (positiveCost j))
  choose q eq bd _ using recovery
  have ages : (fun j => (K j).age) = fun j => (data j).model.age := funext fun j => (data j).age
  rw [ages] at bd
  have denom (i) := (bd i).trans cap
  have qpos (i) : 0 ≤ q i := by exact_mod_cast (eq i ▸ hp i : (0:ℝ) ≤ (q i:ℝ))
  let A := M.map (Int.cast : ℤ → ℚ)
  have nc (i j) : (A i j:ℝ) = m i j := by simp [A,m]
  have qbal (i) : (q i:ℝ) = localBudget (fun v j => (A v j:ℝ)) F (fun v => (q v:ℝ)) i := by
    simpa only [nc,eq] using balance i
  have ed (D : ℕ) (hD : ∀ i, (q i).den ≤ D) := exactPriceRun n e e D A (priceAnswerValue solve) F q
    (Nat.pos_of_ne_zero hn) ((q ⟨0,Nat.pos_of_ne_zero hn⟩).den_pos.trans_le (hD _))
    (fun i j => by dsimp only [A,Matrix.map_apply]; exact_mod_cast (entries i j).1)
    (fun i => by dsimp only [A,Matrix.map_apply]; exact_mod_cast degree i)
    (fun j => by dsimp only [A,Matrix.map_apply]; exact_mod_cast columns j) bounded lip oracle qpos hD qbal
  refine ⟨q,by simpa only [if_neg hn] using ed _ denom,
    by simpa only [graphExactPriceVector,if_neg hn] using ed _ bd,qpos,?_⟩
  intro i
  apply Rat.cast_injective (α := ℝ)
  push_cast
  simp_rw [oracle]
  have endpoint (j : Fin e) : ((∑ v, (M v j:ℚ)*q v : ℚ):ℝ) = endpointPrice m p j := by
    push_cast
    simp [endpointPrice,m,eq]
  simp only [endpoint,eq]
  exact balance i

theorem graphPriceFromLPs : GraphPriceFromLPs := by
  intro n e s d K ch data M solve H entries columns
  obtain ⟨p,_,old,rest⟩ := graphPriceWithBound n e s d K ch data M solve H entries columns _ le_rfl
  exact ⟨p,old,rest⟩

#print axioms graphPriceWithBound
#print axioms graphPriceFromLPs

end RestlessMatchings.Planning.BPMRuntime
