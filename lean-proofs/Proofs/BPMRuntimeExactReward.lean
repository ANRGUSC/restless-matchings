import Statements.BPMRuntimeExactReward
import Proofs.BPMRuntimeExactPlan
import Proofs.BPMRuntimeDesignation

namespace RestlessMatchings.Planning.BPMRuntime
open BPM

theorem exactGraphReward : ExactGraphReward := by
  intro u v e s d K ch data left right solve A _ acts H matching result lp rp c solution
  obtain ⟨_,hl,hr,bal⟩ := exactBipartitePrices u v e s d K ch data left right solve H
  let rows := fun j => solvedEdgeOfOutput (K j) (data j).model (max (c j) 0) (solution j).x (solution j).y
    (data j).age (data j).rewards (data j).factors (data j).weights (solution j).correct
  have nonneg (j) : 0 ≤ c j := add_nonneg (hl _) (hr _)
  have endpoint (j) : (rows j).c = c j := max_eq_left (nonneg j)
  refine ⟨rows, fun j => ⟨rfl,endpoint j,rfl,rfl,?_⟩,?_⟩
  · change outputWidth _ (max (c j) 0) _ = _
    exact congrArg (fun a => outputWidth (data j).model a (solution j).x) (max_eq_left (nonneg j))
  obtain ⟨sched,factor,slot⟩ := costedBPMDesignation K ch left right acts rows
    (fun x => (lp x:ℝ)) (fun y => (rp y:ℝ)) (List.finRange e) (by simp) H matching
    (fun j => by rw [endpoint]; exact Rat.cast_add ..)
    (fun x => Rat.cast_nonneg.mpr (show 0 ≤ lp x from hl x))
    (fun y => Rat.cast_nonneg.mpr (show 0 ≤ rp y from hr y))
  have exactBalance : residualNorm left right (pricesFromLP rows).w (fun x => (lp x:ℝ))
      (fun y => (rp y:ℝ)) = 0 := bal
  refine ⟨sched,by simpa only [add_zero] using factor 0 0 le_rfl (by norm_num) (by simp [exactBalance]),?_⟩
  intro z w cap record l r il ir keys widths agree
  simpa only [List.length_finRange] using slot z w cap record l r il ir keys
    (fun j _ => widths j) (fun j _ => agree j)

#print axioms exactGraphReward

end RestlessMatchings.Planning.BPMRuntime
