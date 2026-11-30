import Statements.LocalPriceLP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RestlessMatchings.Planning.LocalLP
open scoped BigOperators
noncomputable section

private theorem coefficients {S D : Type} [Fintype S] [DecidableEq S]
    (m : Input S D) (v : S → ℝ) (i : S) (d : D) :
    (∑ j, ((m.switch i d*(m.weight i j-if j=i then ∑ k, m.weight i k else 0) : ℚ):ℝ)*v j) =
    (m.switch i d:ℝ)*(∑ j, (m.weight i j:ℝ)*(v j-v i)) := by
  simp only [Rat.cast_mul, Rat.cast_sub, apply_ite Rat.cast, Rat.cast_zero]
  simp_rw [mul_assoc, sub_mul, mul_sub]
  simp only [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  congr 1
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [show ((∑ k, m.weight i k : ℚ):ℝ) = ∑ k, (m.weight i k:ℝ) from
    map_sum (Rat.castHom ℝ) (m.weight i) Finset.univ]

theorem localPriceReduction : LocalPriceReduction := by
  classical
  intro S D _ _ _ K m c age reward factor weight
  have equival (w : ℝ) (v : S → ℝ) : LPFeasible m c w v ↔ 0 ≤ w ∧ K.Feasible c w v := by
    have atEnd (i : S) (d : D) :
        let a := row m c (some (i,d))
        ((a.1:ℝ)*w+(∑ j, (a.2.1 j:ℝ)*v j) ≤ (a.2.2:ℝ)) ↔ 0 ≤ K.slack c w v i (K.age d) := by
      dsimp only [row]
      rw [coefficients,ThresholdData.slack,ThresholdData.drift,reward,factor]
      simp only [weight, age, Rat.cast_sub,Rat.cast_neg,Rat.cast_natCast]
      constructor <;> intro h <;> linarith
    constructor
    · intro lp
      have h := lp none
      simp [row] at h
      have hw : 0 ≤ w := by linarith
      refine ⟨hw, ?_⟩
      intro i n hn
      obtain ⟨l,u,t,ht,ht',htime,hfactor⟩ := K.endpoints i n hn
      have hlo := mul_nonneg (sub_nonneg.mpr ht') ((atEnd i l).mp (lp _))
      have hup := mul_nonneg ht ((atEnd i u).mp (lp _))
      have hg := mul_le_mul_of_nonneg_right htime hw
      unfold ThresholdData.slack at hlo hup ⊢
      rw [hfactor]
      linarith only [hlo,hup,hg]
    · intro ⟨hw,ok⟩ k
      cases k with
      | none => simpa [row] using hw
      | some pair => exact (atEnd pair.1 pair.2).mpr (ok _ _ (K.age_pos _))
  refine ⟨equival,?_,by simp,by simp⟩
  intro w
  unfold ThresholdData.Minimizes
  have eq : {h : ℝ | 0 ≤ h ∧ ∃ v, K.Feasible c h v} = {h : ℝ | ∃ v, LPFeasible m c h v} := by
    ext h
    constructor
    · rintro ⟨hw,v,ok⟩; exact ⟨v,(equival h v).mpr ⟨hw,ok⟩⟩
    · rintro ⟨v,ok⟩
      exact ⟨((equival h v).mp ok).1,v,((equival h v).mp ok).2⟩
  rw [eq]

#print axioms localPriceReduction
end
end RestlessMatchings.Planning.LocalLP
