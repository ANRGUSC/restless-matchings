import Statements.RedrawRuntimePriorityPlan
import Proofs.RedrawRuntimePadding
import Proofs.RedrawRuntimePricing
import Proofs.RedrawRuntimeExecution

namespace RestlessMatchings.RedrawRuntime
open MainRegret RedrawFit RedrawRegret Prediction Estimation Planning BPM

theorem priorityLearnerReward : PriorityLearnerReward := by
  classical
  intro m n _ _ hmn S p₀ ρ hS hp h0 h1
  obtain ⟨C,pos,regret⟩ := correctedRewardForSchedule m n hmn S p₀ ρ hS hp h0 h1
  refine ⟨C,pos,?_⟩
  intro s bound r hr T hT q D fitter solver fitted
  have ratio : (ρ.num.natAbs:ℚ)/ρ.den = ρ := by
    have eq := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h0)
    have cast : (ρ.num.natAbs:ℚ)=(ρ.num:ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun i : ℤ => (i:ℚ)) eq
    rw [cast,Rat.num_div_den]
  have lt : ρ.num.natAbs < ρ.den := by
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr ρ.den_pos)).mp (ratio.trans_lt h1)
  have real : (ρ.num.natAbs:ℝ)/ρ.den=(ρ:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_natCast] using congrArg (fun a : ℚ => (a:ℝ)) ratio
  have cutoff := cutoffAndEmpiricalEncoding.1 _ _ _ lt hT
  have hD : 0 < D := cutoff.1
  have tail : (ρ:ℝ)^D ≤ (T:ℝ)⁻¹ := by simpa only [real,one_div] using cutoff.2.2.1
  have covers (e : Edge m n) : e ∈ learnerOrder m n := by
    apply List.mem_map.mpr
    exact ⟨edgeNumber m n e,by simp,(edgeNumber m n).symm_apply_apply e⟩
  have card : Fintype.card (Fin m) ≤ Fintype.card (Fin n) := by simpa using hmn
  have plan (u : (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀) : Nonempty (PriorityPlan s u r hr D T (solver u)) := by
    obtain ⟨p,success,out,l,rr,values⟩ := fittedGraphPricing m n hmn s ρ p₀ u r hr h1 hp D T hD hT (solver u)
    obtain ⟨base,w,th,_,dr,_,_,ages,_⟩ := learnerScheduleAssembly m n hmn s ρ p₀ u r hr D _ hD h1 hp out
    obtain ⟨sched,order,_⟩ := paddedPriorityExecution base.price (learnerOrder m n) covers card
    exact ⟨⟨p,success,out,l,rr,values,{base with selector := sched},w,th,dr,ages,order⟩⟩
  let make := fun u => (plan u).some
  refine ⟨make,?_⟩
  intro P θ w reg law prior v
  have eqQ : q = cubicCover n T := congrArg Prod.fst (coverSearchCorrect n T (Nat.pos_of_ne_zero (NeZero.ne n))).1
  let fitAt := fun e a => (fitter e a).fit
  have same : fitted = fun (hist : Data (fun e => Fin (s e+1)) q) e =>
      fitAt e (uniformEmpirical (hist e).1 q (hist e).2) := by
    funext hist e
    exact congrArg (fitAt e) (preparedObserved hist e)
  change v.value T _/3 - correctedReward hmn P prior _ hr T q D fitted (fun hist => (make (fitted hist)).policy) ≤ _
  rw [same,eqQ]
  exact regret _ (fun e => by simpa using bound e) _ hr T hT D tail fitAt
    (fun e a => (fitter e a).nearest) (fun u => (make u).policy)
    (fun u => (make u).positive) P θ w reg law prior v

#print axioms priorityLearnerReward
end RestlessMatchings.RedrawRuntime
