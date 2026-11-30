import SolverAudit.Statements.LearnerClearingSlot
import SolverAudit.Statements.LearnerModelTable
import SolverAudit.Statements.LearnerWidths
import Statements.RedrawRuntimePhaseBounds

namespace RestlessMatchings.NativeSolver
open OAI.ExactQuantumFactoring.BitStackProgram
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Planning BPM Polynomial

noncomputable def learnerPreprocessing (g : Binary.Engine) : Polynomial ℕ :=
  initPhasePolynomial+Binary.FitMachine.fitPhasePolynomial g+Binary.FitMachine.allReadsPolynomial g+
    fieldsPolynomial g+prepPolynomial g+(Binary.InitialLabels.initPolynomial (slotWidthPolynomial g)+queueStartPolynomial g+widthPolynomial g)

noncomputable def HistoryExecution {m n S R T : ℕ} [NeZero m] [NeZero n] (hmn : m≤n) (g : Binary.Engine) (calls : g.Calls)
    (s : Edge m n → ℕ) {ρ p₀ : ℚ} (valid : ∀ e, ∃ t w, Regular ρ p₀ t (w : Fin (s e+1) → ℝ))
    (r : ∀ e, Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ)))
    (hist : Data (fun e => Fin (s e+1)) (executableCover n T).1) :
    let fit := fun e => (nativeFitVector g calls (RedrawRuntime.Binary.preparedMatrix (s e+1).bits (observedCounts hist e)) ρ p₀ (valid e)).fit
    PriorityPlan s fit r hr (executableCutoff ρ.num.natAbs ρ.den T).1 T
      (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e)) → Prop := by
  intro fit plan
  let x := learnerInputSize m n S R T ρ p₀
  let D := (executableCutoff ρ.num.natAbs ρ.den T).1
  let h := (learnerLayoutPolynomial g.B g.E).eval x
  let cover := RedrawRuntime.Binary.coverWords n.bits T.bits
  exact ∃ proper live,
    let cutoff := RedrawRuntime.Binary.learnerCutoff ρ.num.natAbs.bits ρ.den.bits T.bits proper live
    let charge := cover.2+cutoff.2+copiedFitsCost s hist+
      (∑ e, Binary.FitMachine.ticks g (Binary.FitMachine.historyInput ρ p₀ hist e))+
      Binary.FitMachine.historyReadCost g ρ p₀ hist+fittedFieldsWork s fit D h
    RedrawRuntime.Binary.value cover.1=(executableCover n T).1 ∧ cutoff.1=D ∧
    (∀ e, let src := Binary.FitMachine.historyInput ρ p₀ hist e
      let run := Binary.FitMachine.execute g
      Runs run.program (singletonStore run.input (Binary.FitMachine.srcCode src))
        (singletonStore run.output (Binary.solutionCode (Binary.FitMachine.historyOutput g ρ p₀ hist e)))
        (Binary.FitMachine.ticks g src)) ∧
    (∀ e (state : Option (Fin (s e+1))),
      let request := Binary.FitMachine.fieldRequest g ρ p₀ hist e state
      let run := Binary.FitMachine.fieldReader
      Runs run.program (singletonStore run.input (Binary.FitMachine.fieldRequestCode request))
        (singletonStore run.output (ratCode (state.elim (fit e).persistence (fit e).weights)))
        (Binary.FitMachine.fieldTicks request)) ∧
    (∀ e (i j : Fin (s e+1)) (d : Fin D),
      let out := Binary.modelEntry (fit e) j D h (d.val+1)
      out.1=(fittedPriceInput (fit e) (r e) D).switch i d ∧
        out.2.1=(fittedPriceInput (fit e) (r e) D).weight i j) ∧
    PlanExecutionWithCost g calls s fit r hr plan x charge ((learnerPreprocessing g).eval x)
      (fun i => labelBootTicks x g hist+queueBootTicks x i+widthCost g m n S R T ρ p₀)
      (fun i => WidthsWritten g m n S R T ρ p₀ ∧ StartMemory hmn x hist i ∧
        ClearingStepImplementation hmn S R i ((clearingStepPolynomial g).eval x))

end RestlessMatchings.NativeSolver
