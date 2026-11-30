import Statements.RedrawLearning
import Proofs.RedrawInitialization
import Proofs.RedrawFit
import Proofs.RedrawPlanner

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM Estimation RedrawFit
noncomputable section

theorem regular_true_diameter {I : Type} [Fintype I] [DecidableEq I] (P : I → Law I)
    {ρ p₀ : ℚ} {θ : ℝ} {w : I → ℝ} (reg : Regular ρ p₀ θ w)
    (truth : ∀ i j, probability (P i) (· = j) = entry θ w i j) (i k : I) :
    TVLe (P i) (P k) (ρ:ℝ) := by
  apply (tv_iff_subsets _ _ _).2
  intro F
  have mass (j : I) : probability (P j) (· ∈ F) = (if j ∈ F then θ else 0) + ∑ l ∈ F, w l := by
    simp only [probability_subset,truth,entry,Finset.sum_add_distrib,Finset.sum_ite_eq]
  rw [mass i,mass k,add_sub_add_right_eq_sub]
  by_cases hi : i ∈ F <;> by_cases hk : k ∈ F <;>
    simp [hi,hk,abs_of_nonneg reg.1,reg.2.1,reg.1.trans reg.2.1]

/-- Composition with an arbitrary price constructor, specialized below to
the dyadic rounded iterates and finite greedy scheduler. -/
theorem learning_from_price_constructor (make : FittedPlannerExistence) : PersistentRedrawLearning := by
  classical
  intro lp m n _ _ hmn S _ _ _ D T hD hT P prior r p₀ ρ hp hρ hρ' θ w reg truth hr
  dsimp only
  let E := (Fintype.card (Edge m n) : ℝ)
  let δ := (T:ℝ)⁻¹
  let X := Real.log (4*E*D/δ)
  let Λ := (1-(ρ:ℝ))⁻¹
  let C := (1+Λ)/3+1/(p₀:ℝ)
  let a := (m:ℝ)*n/3
  let b := 12*m*C*Λ*Real.sqrt ((D+X)/(p₀:ℝ))
  let qmin := ⌈32*(p₀:ℝ)⁻¹*X⌉₊
  let q := explorationChoice a b T qmin
  have hpos : (0:ℝ) < p₀ := by exact_mod_cast hp
  have hρr : (0:ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρr' : (ρ:ℝ) < 1 := by exact_mod_cast hρ'
  have hdiam := fun e => regular_true_diameter (P e) (reg e) (truth e)
  have hentry (e i j) : (p₀:ℝ) ≤ probability (P e i) (· = j) := by
    rw [truth]
    exact (reg e).2.2.2.2 i j
  obtain ⟨c,hc,hclog,hmin,hcut,perf⟩ := optimizedRedrawRegret m n hmn S D T hD hT
    P prior r p₀ ρ hpos hρr hρr' hdiam hentry hr
  obtain ⟨fit,_,hfd,hproj⟩ := redrawNearestFit lp (Edge m n) S ρ p₀ P θ w reg truth q
  have hδ : 0 < δ := inv_pos.mpr (Nat.cast_pos.mpr (zero_lt_one.trans hT))
  choose f hfac using fun ω => make m n hmn S (fit ω) r hr c hc hρ' hp δ hδ
  exact ⟨c,hc,hclog,hmin,hcut,fit,f,hproj,hfac,fun ht => perf ht _ hfd hproj f hfac⟩

#print axioms learning_from_price_constructor

theorem persistentRedrawLearning : PersistentRedrawLearning :=
  learning_from_price_constructor dyadic_fitted_schedule

#print axioms persistentRedrawLearning
end
end RestlessMatchings.RedrawRegret
