import Statements.LocalOptimum
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace RestlessMatchings.Planning

open scoped BigOperators
open RestlessMatchings.Prediction
variable {S D : Type} [Fintype S]

private theorem one_arc (K : ThresholdData S D) (c w : ℝ) (v : S → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hw : w ≤ 1) (hr : UnitTest K.reward) (feas : K.Feasible c w v)
    (i j : S) :
    K.factor i 1 * K.weight i j * v j ≤
      c + 1 + (K.factor i 1 * ∑ l, K.weight i l) * v i := by
  have drift : K.drift v i = (∑ l, K.weight i l * v l) - (∑ l, K.weight i l) * v i := by
    simp only [ThresholdData.drift, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have small : K.weight i j * v j ≤ ∑ l, K.weight i l * v l :=
    Finset.single_le_sum (fun l _ => mul_nonneg (K.weight_nonneg i l) (hv l)) (Finset.mem_univ j)
  have h := feas i 1 (by decide)
  simp only [ThresholdData.slack, drift, Nat.cast_one, one_mul] at h
  linarith [mul_le_mul_of_nonneg_left small (K.factor_pos i).le, (hr i).1]

private theorem path_bound (K : ThresholdData S D) (c : ℝ) (hr : UnitTest K.reward) {m i : S}
    (path : Relation.ReflTransGen (fun x y => 0 < K.weight x y) m i) :
    ∃ B : ℝ, ∀ (w : ℝ) (v : S → ℝ), w ≤ 1 → K.Feasible c w v →
      (∀ j, 0 ≤ v j) → v m = 0 → v i ≤ B := by
  induction path with
  | refl => exact ⟨0, fun _ _ _ _ _ hm => hm.le⟩
  | @tail i j _ arc ih =>
    obtain ⟨B, hB⟩ := ih
    let coeff := K.factor i 1 * ∑ l, K.weight i l
    have hcoeff : 0 ≤ coeff := mul_nonneg (K.factor_pos i).le
      (Finset.sum_nonneg fun l _ => K.weight_nonneg _ _)
    refine ⟨(c + 1 + coeff * B) / (K.factor i 1 * K.weight i j), ?_⟩
    intro w v hw hf hv hm
    apply (le_div_iff₀ (mul_pos (K.factor_pos i) arc)).2
    rw [mul_comm (v j)]
    apply (one_arc K c w v hv hw hr hf i j).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB w v hw hf hv hm) hcoeff)

theorem local_optimum : LocalOptimumStatement := by
  intro S D _ _ K c hc hr
  classical
  have perPath (i j : S) := path_bound K c hr (K.connected i j)
  choose C hC using perPath
  let bound := fun j => ∑ i, |C i j|
  have bounded {w : ℝ} {v : S → ℝ} (hw : w ≤ 1) (hf : K.Feasible c w v)
      (hv : ∀ i, 0 ≤ v i) (m : S) (hm : v m = 0) : v ≤ bound := by
    intro j
    exact (hC m j w v hw hf hv hm).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (C i j)) (Finset.mem_univ m)))
  let box := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (fun _ : S => (0:ℝ)) bound
  let feasibleSet : Set (ℝ × (S → ℝ)) := {p | K.Feasible c p.1 p.2}
  have closed : IsClosed feasibleSet := by
    have h : feasibleSet = ⋂ (i : S) (n : ℕ) (_ : 1 ≤ n),
        {p : ℝ × (S → ℝ) | 0 ≤ K.slack c p.1 p.2 i n} := by
      ext p
      simp [feasibleSet, ThresholdData.Feasible]
    rw [h]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro n
    apply isClosed_iInter
    intro _
    apply isClosed_le continuous_const
    unfold ThresholdData.slack ThresholdData.drift
    fun_prop
  have compact : IsCompact (box ∩ feasibleSet) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right closed
  have zeroFeas : K.Feasible c 1 (fun _ => 0) := by
    intro i n hn
    simp only [ThresholdData.slack, ThresholdData.drift, sub_self, mul_zero,
      Finset.sum_const_zero, sub_zero, mul_one]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [(hr i).2]
  have witness : (box ∩ feasibleSet).Nonempty := by
    refine ⟨(1, fun _ => 0), ⟨⟨zero_le_one, le_rfl⟩, le_rfl, ?_⟩, zeroFeas⟩
    exact fun j => Finset.sum_nonneg (fun i _ => abs_nonneg (C i j))
  obtain ⟨a, ha, hmin⟩ := compact.exists_isMinOn witness (continuous_fst.continuousOn :
    ContinuousOn (fun p : ℝ × (S → ℝ) => p.1) _)
  refine ⟨a.1, ⟨ha.1.1.1, a.2, ha.2⟩, ?_⟩
  rintro h ⟨hn, v, hf⟩
  by_cases hw : h ≤ 1
  · obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
    let v' := fun i => v i - v m
    have hd (i : S) : K.drift v' i = K.drift v i := by
      unfold ThresholdData.drift
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [v']
      ring
    have hfeas : K.Feasible c h v' := fun i n hi => by
      simpa only [ThresholdData.slack, hd] using hf i n hi
    have hv : ∀ i, 0 ≤ v' i := fun i => sub_nonneg.mpr (hm i (Finset.mem_univ _))
    exact hmin (show (h, v') ∈ box ∩ feasibleSet from
      ⟨⟨⟨hn,hw⟩,hv,bounded hw hfeas hv m (sub_self _)⟩,hfeas⟩)
  · exact ha.1.1.2.trans (le_of_not_ge hw)

#print axioms local_optimum

end RestlessMatchings.Planning
