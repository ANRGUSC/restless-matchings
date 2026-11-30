import SolverAudit.Statements.LearnerInstalled

namespace RestlessMatchings.NativeSolver
open Polynomial OAI.Optimization.LinearProgramming.RAM
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Planning BPM BPMRuntime CorrectedPricing

abbrev DeploymentAt {m n D T : ℕ} (g : Binary.Engine) (calls : g.Calls)
    (s : Edge m n → ℕ) {ρ p₀ : ℚ} (fit : ∀ e, Fit (Fin (s e+1)) ρ p₀)
    (r : ∀ e, Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ)))
    (plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e))) (x : ℕ) :=
  let E := Binary.engineEnvelope g X
  InstalledPlan g calls s fit r hr plan (E.queryWidth.eval ((Binary.finalQuerySize g X).eval
    ((learnerLayoutPolynomial g.B g.E).eval x))) (E.outputWidth.eval ((Binary.finalQuerySize g X).eval
    ((learnerLayoutPolynomial g.B g.E).eval x)))

/-- Bounds the real graph clock and final vector/table computations by
source parameters, and deploys that same plan in every slot. -/
def PlanExecutionWithCost {m n D T : ℕ} (g : Binary.Engine) (calls : g.Calls)
    (s : Edge m n → ℕ) {ρ p₀ : ℚ} (fit : ∀ e, Fit (Fin (s e+1)) ρ p₀)
    (r : ∀ e, Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ)))
    (plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e))) (x : ℕ) (charge budget : ℕ)
    (start : DeploymentAt g calls s fit r hr plan x → ℕ := fun _ => 0)
    (ready : DeploymentAt g calls s fit r hr plan x → Prop := fun _ => True) : Prop :=
  let h := (learnerLayoutPolynomial g.B g.E).eval x
  let E := Binary.engineEnvelope g X
  let H := (Binary.finalQuerySize g X).eval h
  let a := fun j => let e := (edgeNumber m n).symm j; learnerLayout (fit e) (r e) (hr e) D
  let setup := setupPriceLoop (List.replicate (m+n) false) (List.replicate n false) T.bits
  let physical := Binary.engineGraphRunSetup g calls X h setup T.bits (leftIndex m n) (rightIndex m n) (observedMask m n) a
  let w := Binary.engineLane g X h (m*n)
  let grid := (Binary.loadLane w setup.grid).1
  physical.1.map (vertexPrices grid)=some plan.prices ∧
    ∃ installed : InstalledPlan g calls s fit r hr plan (E.queryWidth.eval H) (E.outputWidth.eval H),
      charge+(setup.cost+physical.2+Binary.laneSizeTicks E.outputWidth h (m*n) (m+n)+installed.work H)+start installed ≤ budget ∧
      PaddedSlotImplements plan.policy.selector (installed.tables H).1 ((slotPolynomial g).eval x) ∧
      WithSlotFeedback plan.policy.selector (installed.tables H).1 ((feedbackPolynomial g).eval x) ∧ ready installed

end RestlessMatchings.NativeSolver
