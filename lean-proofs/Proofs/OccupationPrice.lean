import Statements.OccupationPrice
import Proofs.PlannerConstruction
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace RestlessMatchings.Planning.BPM
open LocalPlanner Prediction Matrix
open scoped BigOperators
noncomputable section

/-- A finite stochastic matrix admits nonzero nonnegative invariant mass.
The signed left invariant vector exists since the constant vector is right
invariant. Its componentwise absolute value is subinvariant; equal total
mass on the two sides then gives equality in every coordinate. -/
private theorem invariant_mass {S : Type} [Fintype S] [Nonempty S] [DecidableEq S]
    (P : Matrix S S ℝ) (nn : ∀ i j, 0 ≤ P i j) (row : ∀ i, ∑ j, P i j = 1) :
    ∃ μ : S → ℝ, (∀ i, 0 ≤ μ i) ∧ (∃ i, 0 < μ i) ∧ ∀ j, (∑ i, μ i * P i j) = μ j := by
  have hone : P *ᵥ (1 : S → ℝ) = 1 := by
    funext i
    simpa [mulVec,dotProduct] using row i
  have ker : (P-1).det = 0 := exists_mulVec_eq_zero_iff.mp ⟨1,one_ne_zero,by
    rw [sub_mulVec,one_mulVec,hone,sub_self]⟩
  obtain ⟨v,hv,hleft⟩ := exists_vecMul_eq_zero_iff.mpr ker
  have signed : v ᵥ* P = v := by
    rw [vecMul_sub,vecMul_one,sub_eq_zero] at hleft
    exact hleft
  have nonzero : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i,hi⟩ := nonzero
  let μ := fun j => |v j|
  let next := fun j => ∑ k, μ k * P k j
  have hle (j) : μ j ≤ next j := by
    calc
      μ j = |∑ k, v k * P k j| := congrArg abs (congrFun signed j).symm
      _ ≤ ∑ k, |v k*P k j| := Finset.abs_sum_le_sum_abs _ _
      _ = next j := by simp only [next,μ,abs_mul,abs_of_nonneg (nn _ _)]
  have mass : ∑ j, next j = ∑ j, μ j := by
    calc
      _ = ∑ k, ∑ j, μ k*P k j := Finset.sum_comm
      _ = _ := by simp only [← Finset.mul_sum,row,mul_one]
  have zeros : ∑ j, (next j-μ j) = 0 := by rw [Finset.sum_sub_distrib,mass,sub_self]
  refine ⟨μ,fun j => abs_nonneg _,⟨i,abs_pos.mpr hi⟩,?_⟩
  intro j
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hle j))).mp
    zeros j (Finset.mem_univ j))

private theorem weighted_slack {S D : Type} [Fintype S] [Fintype D]
    {age : D → ℕ} {P : S → D → S → ℝ} (r v : S → ℝ) (c w : ℝ) (x : Occupation age P) :
    (∑ i, ∑ d, x.plays i d * (c + (age d:ℝ)*w - r i - ((∑ j, P i d j*v j)-v i))) =
      (∑ i, ∑ d, (age d:ℝ)*x.plays i d)*w - (rewardRate r x - c*playMass x) := by
  have cancel : (∑ i, ∑ d, x.plays i d * (∑ j, P i d j*v j)) =
      ∑ j, ∑ d, x.plays j d*v j := by
    calc
      _ = ∑ i, ∑ d, ∑ j, (x.plays i d * P i d j) * v j := by simp only [Finset.mul_sum,mul_assoc]
      _ = ∑ i, ∑ j, ∑ d, (x.plays i d * P i d j) * v j := by
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ j, ∑ i, ∑ d, (x.plays i d * P i d j) * v j := Finset.sum_comm
      _ = ∑ j, (∑ d, x.plays j d)*v j := by simp only [← x.flow,Finset.sum_mul]
      _ = _ := by simp only [Finset.sum_mul]
  calc
    _ = (∑ i, ∑ d, (((age d:ℝ)*x.plays i d)*w - (r i*x.plays i d-c*x.plays i d) -
        x.plays i d*(∑ j, P i d j*v j) + x.plays i d*v i)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
      rw [cancel]
      simp only [rewardRate,playMass,Finset.sum_mul,Finset.mul_sum]
      ring

theorem occupationPriceEquality : OccupationPriceEquality := by
  classical
  intro E S D _ _ _ _ K ch H e c w hc opt
  let age := (K e).age
  let P := fun i t j => plannerEntry (K e) i (age t) j
  let obj := fun x : Occupation age P => rewardRate (K e).reward x - c*playMass x
  have drift (v : S e → ℝ) (i : S e) (d : D e) :
      (∑ j, P i d j*v j)-v i = (K e).factor i (age d)*(K e).drift v i := by
    rw [← H.row e i (age d) ((K e).age_pos d) v]
    exact represented_drift H e i (age d) ((K e).age_pos d) v
  have identity (v : S e → ℝ) (x : Occupation age P) :
      (∑ i, ∑ d, x.plays i d*(K e).slack c w v i (age d)) =
      (∑ i, ∑ d, (age d:ℝ)*x.plays i d)*w-obj x := by
    simpa only [obj,ThresholdData.slack,drift] using weighted_slack (K e).reward v c w x
  have upper (x : Occupation age P) : obj x ≤ w := by
    obtain ⟨v,hv⟩ := opt.1.2
    have h := Finset.sum_nonneg (s := (Finset.univ : Finset (S e))) fun i _ =>
      Finset.sum_nonneg (s := (Finset.univ : Finset (D e))) fun d _ =>
        mul_nonneg (x.nonneg i d) (hv i (age d) ((K e).age_pos d))
    rw [identity v x] at h
    linarith only [h,mul_le_mul_of_nonneg_right x.time opt.1.1]
  suffices attained : ∃ x : Occupation age P, obj x = w by
    obtain ⟨x,hx⟩ := attained
    have hb : BddAbove (Set.range obj) := ⟨w,by rintro _ ⟨u,rfl⟩; exact upper u⟩
    have top : sSup (Set.range obj) ≤ w := csSup_le ⟨_,x,rfl⟩ (by rintro _ ⟨u,rfl⟩; exact upper u)
    exact ⟨le_antisymm top (by rw [← hx]; exact le_csSup hb ⟨x,rfl⟩),x,hx⟩
  by_cases hw : 0 < w
  · obtain ⟨v,_,_,_,tight⟩ := local_thresholds (K e) c w hc hw opt
    choose t ht _ _ using tight
    let R : Matrix (S e) (S e) ℝ := fun i j => P i (t i) j
    have hnn (i j : S e) : 0 ≤ R i j := by
      let μ := ch.row e i (age (t i))
      have h := μ.mono (fun _ => 0) (fun l => if l=j then 1 else 0)
        (fun l => by change (0:ℝ) ≤ if l=j then 1 else 0; split <;> norm_num)
      rw [Law.constant] at h
      change 0 ≤ (ch.row e i (age (t i))).mean _ at h
      rw [H.row _ _ _ ((K e).age_pos _)] at h
      simpa [R,P,mul_ite] using h
    have hrow (i : S e) : ∑ j, R i j = 1 := by
      have h := H.row e i (age (t i)) ((K e).age_pos _) (fun _ => 1)
      simpa only [R,P,Law.constant,mul_one] using h.symm
    obtain ⟨μ,hμ,⟨i₀,hi₀⟩,hinv⟩ := invariant_mass R hnn hrow
    let τ := ∑ i, (age (t i):ℝ)*μ i
    have hp (i : S e) : (0:ℝ)<age (t i) := Nat.cast_pos.mpr ((K e).age_pos _)
    have htau : 0 < τ := (mul_pos (hp _) hi₀).trans_le (Finset.single_le_sum
      (fun i _ => mul_nonneg (hp i).le (hμ i)) (Finset.mem_univ i₀))
    let play := fun i (d : D e) => if t i=d then μ i/τ else 0
    have time : (∑ i, ∑ d, (age d:ℝ)*play i d) = 1 := by
      simp only [play,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,mul_div_assoc']
      simpa only [div_eq_mul_inv,Finset.sum_mul,τ] using div_self htau.ne'
    let x : Occupation age P := {
      plays := play
      nonneg := fun i d => by
        dsimp only [play]
        split
        · exact div_nonneg (hμ _) htau.le
        · exact le_rfl
      time := time.le
      flow := fun j => by
        simp only [play,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
        have h := congrArg (fun y : ℝ => y/τ) (hinv j)
        simp only [div_eq_mul_inv,Finset.sum_mul,R] at h ⊢
        convert h using 1
        apply Finset.sum_congr rfl
        intro i _
        ring }
    have zero : (∑ i, ∑ d, x.plays i d*(K e).slack c w v i (age d)) = 0 := by
      simp [x,play,ite_mul,age,ht]
    have h := identity v x
    rw [zero,show (∑ i, ∑ d, (age d:ℝ)*x.plays i d) = 1 from time,one_mul] at h
    exact ⟨x,by linarith only [h]⟩
  · have hz : w = 0 := le_antisymm (le_of_not_gt hw) opt.1.1
    let x : Occupation age P := ⟨fun _ _ => 0,fun _ _ => le_rfl,by simp,fun _ => by simp⟩
    exact ⟨x,by simp [obj,x,playMass,rewardRate,hz]⟩

#print axioms occupationPriceEquality
end
end RestlessMatchings.Planning.BPM
