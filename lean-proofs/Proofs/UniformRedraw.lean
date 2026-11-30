import Statements.UniformRedraw
import Proofs.StatisticalRedraw

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM Estimation RedrawFit
noncomputable section

theorem uniformPersistentRedraw : UniformPersistentRedraw := by
  classical
  intro m n _ _ hmn S _ _ _ D T hD hT r hr p₀ ρ hp hρ hρ' nonempty
  dsimp only
  let q := redrawQ m n D T p₀ ρ
  let δ := (T:ℝ)⁻¹
  have hpos : (0:ℝ) < p₀ := by exact_mod_cast hp
  have hρr : (0:ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρr' : (ρ:ℝ) < 1 := by exact_mod_cast hρ'
  have hδ : 0 < δ := inv_pos.mpr (Nat.cast_pos.mpr (zero_lt_one.trans hT))
  obtain ⟨c,hc,htail,hmin,hlog⟩ := redrawCutoff ρ T hρr hρr' hT.le
  simp only [one_div] at htail hmin
  choose θ₀ w₀ h₀ using nonempty
  choose fit best using fun (ω : Data S q) e =>
    rationalFit rationalLPOptima (empiricalMatrix (ω e).1 q (ω e).2) ρ p₀ (θ₀ e) (w₀ e) (h₀ e)
  choose f hfac using fun ω => dyadic_fitted_schedule m n hmn S (fit ω) r hr c hc hρ' hp δ hδ
  refine ⟨c,hc,hlog,hmin,htail,fit,f,?_⟩
  intro P θ w reg truth
  have near (ω : Data S q) (b : ℝ) (h : RowsWithin (rawRows q ω) (rowProb P) b) :
      RowsWithin (rawRows q ω) (rowProb (fun e => (fit ω e).law)) b := by
    intro e i F
    let v := fit ω e
    have ht := (max_iff_sets (ω e).1 q (ω e).2 ρ p₀ (θ e) (w e) (reg e) b).mpr
      (fun k U => by simpa only [rawRows,rowProb,probability_subset,truth] using h e k U)
    have hv := (max_iff_sets (ω e).1 q (ω e).2 ρ p₀ (v.persistence:ℝ) _ v.regular b).mp
      ((best ω e _ _ (reg e)).trans ht)
    change |empirical i (· ∈ F) (ω e).1 q (ω e).2-probability (v.law i) (· ∈ F)| ≤ b
    simpa only [probability_subset,Fit.singleton] using hv i F
  refine ⟨near,?_⟩
  intro ht prior v
  have hdiam := fun e => regular_true_diameter (P e) (reg e) (truth e)
  have hentry (e i j) : (p₀:ℝ) ≤ probability (P e i) (· = j) := by
    rw [truth]
    exact (reg e).2.2.2.2 i j
  obtain ⟨c',hc',_,hmin',htail',perf⟩ := optimizedRedrawRegret m n hmn S D T hD hT
    P prior r p₀ ρ hpos hρr hρr' hdiam hentry hr
  have eqc : c' = c := le_antisymm (hmin' c hc htail) (hmin c' hc' htail')
  subst c'
  exact perf ht (fun ω e => (fit ω e).law) (fun ω e => (fit ω e).diameter) near f hfac v

#print axioms uniformPersistentRedraw
end
end RestlessMatchings.RedrawRegret
