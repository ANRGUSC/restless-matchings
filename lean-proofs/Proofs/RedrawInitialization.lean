import Statements.RedrawInitialization
import Proofs.RedrawScheduleRegret
import Proofs.OracleRegret
import Proofs.RedrawCutoff

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM Estimation
noncomputable section

theorem cover_contains {m n : ℕ} [NeZero n] (hmn : m ≤ n) (e : Edge m n) :
    e ∈ assignmentEdges (coveringAssignment hmn e) := by
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  refine ⟨e.1,List.mem_finRange e.1,?_⟩
  exact Prod.ext rfl ((coverIndex_spec hmn e _).mpr rfl)

theorem exists_bad_state {m n : ℕ} {S : Edge m n → Type} [∀ e, Fintype (S e)]
    [∀ e, Nonempty (S e)] {ch : Channels (Edge m n) S} {p₀ ξ : ℝ}
    (f : FittedSchedule ch p₀ ξ) (e : Edge m n)
    (hfac : ∀ x, 0 < f.price.factor e x 1) : ∃ x, 0 ≤ f.price.drift e x := by
  classical
  obtain ⟨x,_,hmin⟩ := Finset.exists_min_image Finset.univ (f.price.v e) Finset.univ_nonempty
  refine ⟨x,?_⟩
  have h := (ch.row e x 1).mono (fun _ => f.price.v e x) (f.price.v e)
    (fun y => hmin y (Finset.mem_univ y))
  rw [Law.constant] at h
  have hh : 0 ≤ f.price.factor e x 1 * f.price.drift e x := by
    rw [← f.rules.model_drift e x 1 le_rfl]
    exact sub_nonneg.mpr h
  exact nonneg_of_mul_nonneg_right hh (hfac x)

theorem actual_hazard {m n : ℕ} [NeZero m] [NeZero n] {S : Edge m n → Type}
    [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)] {ch : Channels (Edge m n) S} {p₀ ξ : ℝ}
    (hmn : m ≤ n) (P : Kernel S) (r : (e : Edge m n) → S e → ℝ) (hr : ∀ e, UnitTest (r e))
    (f : FittedSchedule ch p₀ ξ) (hfac : ∀ e, 0 < f.price.w e → ∀ x, 0 < f.price.factor e x 1)
    (hrow : ∀ e x a, p₀ ≤ probability (P e x) (· = a)) :
    HasHazard (queueClearing hmn P r hr f) p₀ := by
  intro y hy
  let e := firstRemaining y
  obtain ⟨b,hb⟩ := exists_bad_state f e (hfac e (y.retained e (first_mem y hy)))
  exact predictive_hit_lower (P e) p₀ (fun x => decide (0 ≤ f.price.drift e x)) b
    (by simpa using hb) (fun x => hrow e x b) (Law.point (y.labels e).1) _ (Nat.succ_pos _)

theorem initializedRedrawRegret : InitializedRedrawRegret := by
  classical
  intro m n _ _ hmn S _ _ _ D T q c hD P prior r fit p₀ ρ δ ξ hp hρ hρ' hδ hδ' hξ
    trueDiam hrow hdiam hr hproj htime
  dsimp only
  intro hq f hfac
  obtain ⟨⟨sp,osc,span⟩,⟨v₀⟩⟩ := exactOracles hmn P prior r hr ρ hρ hρ' trueDiam
  let clear := fun ω => queueClearing hmn P r hr (f ω)
  let start := fun ω => initState hmn (f ω).price q ω
  have body (v : Horizon.Optimum (CCM.horizonModel (informationModel (design prior r) P))) :=
    scheduledRedrawRegret m n hmn S D T q c hD P prior r fit p₀ ρ δ ξ hp hρ hρ' hδ hδ'
      hξ hrow hdiam hr hproj htime hq sp v span osc f (fun ω => InitState (f ω).price) clear start
      (fun ω => Finset.card_le_univ (start ω).todo)
      (fun ω => actual_hazard hmn P r hr (f ω) (hfac ω) hrow)
      (fun _ y => by
        change 0 ≤ ∑ e ∈ assignmentEdges (coveringAssignment hmn (firstRemaining y)),
          ((trueChannels P r hr).predictive y.labels e).mean (r e)
        exact Finset.sum_nonneg (fun e _ => (mean_unit _ (hr e)).1))
  exact ⟨(body v₀).1,fun v => (body v).2⟩

#print axioms initializedRedrawRegret

theorem optimizedRedrawRegret : OptimizedRedrawRegret := by
  classical
  intro m n _ _ hmn S _ _ _ D T hD hT P prior r p₀ ρ hp hρ hρ' hdiam hrow hr
  dsimp only
  let E := (Fintype.card (Edge m n) : ℝ)
  let δ := (T:ℝ)⁻¹
  let X := Real.log (4*E*D/δ)
  let Λ := (1-ρ)⁻¹
  let C := (1+Λ)/3+1/p₀
  let a := (m:ℝ)*n/3
  let b := 12*m*C*Λ*Real.sqrt ((D+X)/p₀)
  let qmin := ⌈32*p₀⁻¹*X⌉₊
  let q := explorationChoice a b T qmin
  obtain ⟨c,hc,htail,hmin,hc'⟩ := redrawCutoff ρ T hρ hρ' hT.le
  simp only [one_div] at htail hmin
  refine ⟨c,hc,hc',hmin,htail,?_⟩
  intro ht fit hfd hproj f hfac v
  have hT' : 1 < (T:ℝ) := by exact_mod_cast hT
  have hδ : 0 < δ := inv_pos.mpr (zero_lt_one.trans hT')
  have hδ' : δ < 1 := (inv_lt_one₀ (zero_lt_one.trans hT')).mpr hT'
  let e : Edge m n := Classical.choice inferInstance
  have hsize : 1 ≤ (D:ℝ) := by
    exact_mod_cast (show 1 ≤ D from Fintype.card_pos.trans_le (hD e))
  have he : 1 ≤ E := by
    dsimp only [E]
    exact_mod_cast (show 1 ≤ Fintype.card (Edge m n) from Fintype.card_pos)
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨hq,_,bound⟩ := tunedRedrawBudget m n E D p₀ ρ T c hm hn he hsize hp hρ hρ' hT htail
  have regret := initializedRedrawRegret m n hmn S D T q c hD P prior r fit p₀ ρ δ δ hp hρ hρ'
    hδ hδ' hδ.le hdiam hrow hfd hr hproj ht hq f hfac
  exact (regret.2 v).trans bound

#print axioms optimizedRedrawRegret

theorem redrawLearningBounds : RedrawLearningBounds :=
  ⟨initializedRedrawRegret,optimizedRedrawRegret⟩

#print axioms redrawLearningBounds
end
end RestlessMatchings.RedrawRegret
