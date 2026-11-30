import SolverAudit.LearnerDeploy
import SolverAudit.LearnerSlot
import Proofs.RedrawRuntimeCover

namespace RestlessMatchings.NativeSolver
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Planning BPM BPMRuntime
open Polynomial CorrectedPricing
open OAI.Optimization.LinearProgramming.RAM

/-- Finite data needed to reproduce every stored threshold table. The
rows below always use the native algorithm at the plan's own endpoint prices. -/
structure InstalledPlan {m n D T : ℕ} (g : Binary.Engine) (calls : g.Calls) (s : Edge m n → ℕ)
    {ρ p₀ : ℚ} (fit : ∀ e, Fit (Fin (s e+1)) ρ p₀) (r : ∀ e, Fin (s e+1) → ℚ)
    (hr : ∀ e, UnitTest (fun i => (r e i:ℝ)))
    (plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e))) (b B : ℕ) where
  K : ∀ e, ThresholdData (Fin (s e+1)) (Fin D)
  model : ∀ e, RationalEndpoints (K e)
  align : ∀ e, (model e).model=(learnerLayout (fit e) (r e) (hr e) D).model
  fits : ∀ e : Edge m n, (Fraction.ofRat (plan.out.left e.1+plan.out.right e.2)).Fits b
  fields : ∀ e, (learnerLayout (fit e) (r e) (hr e) D).inputBounds b
  sizes : ∀ e, Binary.PriceLayout.outWidth g (s e) D b ≤ B

variable {m n D T : ℕ} {g : Binary.Engine} {calls : g.Calls} {s : Edge m n → ℕ} {ρ p₀ : ℚ}
  {fit : ∀ e, Fit (Fin (s e+1)) ρ p₀} {r : ∀ e, Fin (s e+1) → ℚ} {hr : ∀ e, UnitTest (fun i => (r e i:ℝ))}
  {plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e))} {b B : ℕ}

noncomputable def InstalledPlan.rows (i : InstalledPlan g calls s fit r hr plan b B) (e : Edge m n) :=
  (learnerLayout (fit e) (r e) (hr e) D).finalRow g calls (i.model e) (i.align e) _
    (add_nonneg (plan.out.left_nonneg _) (plan.out.right_nonneg _)) (i.fits e) (i.fields e) (i.sizes e)

noncomputable def InstalledPlan.tables (i : InstalledPlan g calls s fit r hr plan b B) (H : ℕ) :=
  numberedTables (W:=Binary.PriceLayout.finalWidth H b B) i.rows

noncomputable def InstalledPlan.work (i : InstalledPlan g calls s fit r hr plan b B) (H : ℕ) :=
  (∑ e : Edge m n, (Binary.PriceLayout.endpointTicks (plan.out.left e.1) (plan.out.right e.2)+
    (learnerLayout (fit e) (r e) (hr e) D).finalPass g b B (plan.out.left e.1+plan.out.right e.2)))+
      (i.tables H).2

noncomputable def learnerLanePolynomial (g : Binary.Engine) : Polynomial ℕ :=
  let E := Binary.engineEnvelope g X
  300*(3*X+4)^2+20*(X+1)^2*(E.residualLane+E.lane+1)^2+E.loopWork+Binary.laneSizeClock E.outputWidth

noncomputable def paddedFinalPolynomial (b B : Polynomial ℕ) : Polynomial ℕ :=
  let h : Polynomial ℕ := X
  let W := (h+1)*(3*(b+B)+2)+5*(b+B)+4+h+2
  6+h*(5*W+16+(h+2)*(20*W+12)+13*W+12+(2*W+3)*(2*h)+2+(2*W+3)*(3*h))

noncomputable def prepPolynomial (g : Binary.Engine) : Polynomial ℕ :=
  let E := Binary.engineEnvelope g X
  let H := Binary.finalQuerySize g X
  (learnerLanePolynomial g + (Binary.PriceLayout.deployPolynomials g E.queryWidth E.outputWidth).1.comp H).comp
    (learnerLayoutPolynomial g.B g.E)

noncomputable def slotPolynomial (g : Binary.Engine) : Polynomial ℕ :=
  let E := Binary.engineEnvelope g X
  ((paddedFinalPolynomial E.queryWidth E.outputWidth).comp (Binary.finalQuerySize g X)).comp
    (learnerLayoutPolynomial g.B g.E)

noncomputable def finalSizePolynomial (g : Binary.Engine) : Polynomial ℕ :=
  (Binary.finalQuerySize g X).comp (learnerLayoutPolynomial g.B g.E)

noncomputable def slotWidthPolynomial (g : Binary.Engine) : Polynomial ℕ :=
  let E := Binary.engineEnvelope g X
  let B := E.queryWidth+E.outputWidth
  ((X+1)*(3*B+2)+5*B+4+X+2).comp (finalSizePolynomial g)

noncomputable def feedbackPolynomial (g : Binary.Engine) : Polynomial ℕ :=
  slotPolynomial g+Labels.registerPolynomial (slotWidthPolynomial g) (2*finalSizePolynomial g)

end RestlessMatchings.NativeSolver
