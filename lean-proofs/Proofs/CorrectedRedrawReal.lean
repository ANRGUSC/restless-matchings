import Statements.CorrectedRedrawReal
import Proofs.CorrectedRedraw

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM Estimation RedrawFit
noncomputable section

theorem correctedRedrawRealBounds : CorrectedRedrawRealBounds := by
  intro m n _ _ hmn D p₀ ρ hD hp hr hr'
  obtain ⟨p,hp',hp''⟩ := exists_rat_btwn hp
  obtain ⟨b,hb',hb''⟩ := exists_rat_btwn hr'
  have pn : 0<p := by exact_mod_cast hp'
  have bn : 0≤b := by exact_mod_cast hr.trans hb'.le
  have bu : b<1 := by exact_mod_cast hb''
  obtain ⟨C,hC,works⟩ := correctedRedrawStatistical m n hmn D p b hD pn bn bu
  refine ⟨p,b,C,pn,hp''.le,hb'.le,bu,hC,?_⟩
  intro S _ _ _ size nonempty r hrw T hT
  have weak (e : Edge m n) (θ : ℝ) (w : S e → ℝ) (h : RealRedrawBounds ρ p₀ θ w) :
      Regular b p θ w := ⟨h.1,h.2.1.trans hb'.le,h.2.2.1,h.2.2.2.1,
        fun i j => hp''.le.trans (h.2.2.2.2 i j)⟩
  have nonempty' (e : Edge m n) : ∃ θ w, Regular b p θ (w : S e → ℝ) := by
    obtain ⟨θ,w,h⟩ := nonempty e
    exact ⟨θ,w,weak e θ w h⟩
  obtain ⟨_,_,c,hc,_,_,_,fit,f,best,full,perf⟩ := works S size nonempty' r hrw T hT
  exact ⟨c,hc,fit,f,best,full,fun P θ w reg => perf P θ w (fun e => weak e _ _ (reg e))⟩

theorem correctedRedrawLearning : CorrectedRedrawLearning :=
  ⟨correctedRedrawStatistical,correctedRedrawRealBounds⟩

#print axioms correctedRedrawLearning
end
end RestlessMatchings.RedrawRegret
