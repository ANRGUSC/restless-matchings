import Statements.RedrawRuntimeSchedule
import Proofs.RedrawPlanner
import Proofs.BPMRuntimeOutput

namespace RestlessMatchings.RedrawRuntime
open MainRegret Prediction Planning BPM RedrawFit RedrawRegret BPMRuntime

theorem learnerScheduleAssembly : LearnerScheduleAssembly := by
  classical
  intro m n _ _ hmn s ρ p₀ fit r hr D ξ hc hρ hp out
  choose K rew row floor age factors weights using fun e =>
    capped_representation_data (fit e) (fun i => (r e i:ℝ)) D hc hρ hp
  let ch := fittedChannels (fun e => (fit e).law) (fun e i => (r e i:ℝ)) hr D
  let model := fun e => fittedPriceInput (fit e) (r e) D
  let rows := fun e => solvedEdgeOfOutput (K e) (model e) (out.left e.1+out.right e.2)
    (out.primal e) (out.dual e) (age e) (fun i => congrFun (rew e) i) (factors e) (weights e) (out.best e)
  let price := pricesFromLP rows
  have rep : Represents K ch := ⟨fun e i => congrFun (rew e) i,fun e i n _ => row e i n⟩
  let pL := fun i => (out.left i:ℝ)
  let pR := fun j => (out.right j:ℝ)
  have rules := rulesFromLP K ch Prod.fst Prod.snd rows pL pR rep (fun e => Rat.cast_add _ _)
  have hcard : Fintype.card (Fin m) ≤ Fintype.card (Fin n) := by simpa using hmn
  let selector := greedySchedule price hcard
  have span (e : Edge m n) (hw : 0 < price.w e) (i j) :
      |price.v e i-price.v e j| ≤ 1/(p₀:ℝ) := by
    let x := rows e
    obtain ⟨nn,zero,shift⟩ := normalization_spec (K e) x.potential
    have dual := ((LocalLP.localPriceReduction _ _ (K e) x.model x.c x.age x.rewards x.factors x.weights).1
      x.excess (fun l => (x.potential l:ℝ))).mp x.feasible
    have admissible : (K e).Feasible x.c x.excess (price.v e) := by
      intro k t ht
      change 0 ≤ (K e).slack x.c x.excess (fun l => (normalizedPotential x.potential l:ℝ)) k t
      simpa only [ThresholdData.slack,shift] using dual.2 k t ht
    obtain ⟨z,hz⟩ := zero
    exact minimum_potential_span (K e) x.c x.excess p₀ _ (by exact_mod_cast hp)
      (by rw [rew e]; exact hr e) hw x.optimal admissible (fun l => by
        change 0 ≤ (normalizedPotential x.potential l : ℝ); exact_mod_cast nn l)
      ⟨z,by change (normalizedPotential x.potential z:ℝ) = 0; exact_mod_cast hz⟩ (floor e) i j
  let policy : FittedSchedule ch (p₀:ℝ) ξ :=
    ⟨price,pL,pR,selector,fun i => by change 0 ≤ (out.left i:ℝ); exact_mod_cast out.left_nonneg i,
      fun j => by change 0 ≤ (out.right j:ℝ); exact_mod_cast out.right_nonneg j,rules,span,out.residual⟩
  have drift (e i) : price.drift e i = (edgeDrift (model e)
      (normalizedPotential (fun j => out.primal e (some j))) i:ℝ) := by
    change (K e).drift (fun j => (normalizedPotential (fun j => out.primal e (some j)) j:ℝ)) i = _
    simp only [ThresholdData.drift,edgeDrift,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,weights,model,fittedPriceInput]
  refine ⟨policy,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,drift,fun _ => rfl,fun _ => rfl,
    fun e _ => (K e).factor_pos,?_⟩
  intro z
  exact ⟨rfl,rfl,(complete_padding hcard (selector.choose z) (selector.maximal z).2.1).2.2⟩

#print axioms learnerScheduleAssembly
end RestlessMatchings.RedrawRuntime
