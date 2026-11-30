import SolverAudit.LearnerWidths
import SolverAudit.LearnerClearingSlot
import SolverAudit.LearnerModelTable
import SolverAudit.FitRegisters
import Proofs.RedrawRuntimePhaseBounds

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

theorem historyExecution {m n S R T : ℕ} [NeZero m] [NeZero n] (hmn : m≤n) (g : Binary.Engine) (calls : g.Calls)
    (s : Edge m n → ℕ) (hs : ∀ e, s e+1 ≤ S) {ρ p₀ : ℚ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ht : 0 < T)
    (valid : ∀ e, ∃ t w, Regular ρ p₀ t (w : Fin (s e+1) → ℝ))
    (r : ∀ e, Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ)))
    (hist : Data (fun e => Fin (s e+1)) (executableCover n T).1) :
    let fit := fun e => (nativeFitVector g calls (RedrawRuntime.Binary.preparedMatrix (s e+1).bits (observedCounts hist e)) ρ p₀ (valid e)).fit
    let x := learnerInputSize m n S R T ρ p₀
    ∀ plan : PriorityPlan s fit r hr (executableCutoff ρ.num.natAbs ρ.den T).1 T
      (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e)),
    PlanExecution g calls s fit r hr plan x → HistoryExecution (S:=S) (R:=R) hmn g calls s valid r hr hist plan := by
  intro fit x plan base
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨proper,live,cover,cut,copy⟩ := learnerPhaseBounds RedrawRuntime.Binary.learnerCutoff
    RedrawRuntime.Binary.learnerCutoffRuntime m n S R T ρ p₀ hn h0 h1 ht
  obtain ⟨fits,written⟩ := Binary.FitMachine.observedFitsForHistory g m n S R T hn ρ p₀ s hs hist
  have reads := Binary.FitMachine.historyReadCost_le g m n S R T hn ρ p₀ s hs hist
  have registers := Binary.FitMachine.readObservedFit g m n S R T hn ρ p₀ s hs hist
  have width := fitRegisterWidth g calls S T s hs ρ p₀ valid hist
  obtain ⟨fields,identity⟩ := fittedFieldsBound (R:=R) g s hs ρ p₀ h0 h1 ht fit width
  obtain ⟨price,installed,cost,slot,feedback,_⟩ := base
  obtain ⟨sized,sizeCost⟩ := widthsWritten g m n S R T ρ p₀ ht h0 h1
  have clearing := clearingStepImplementation hmn S R h0 h1 ht hs installed
  obtain ⟨start,startCost⟩ := startMemory hmn S R h0 h1 ht hs hist installed
  refine ⟨proper,live,cover,cut,written,?_,fun e => identity e (r e),price,installed,?_,slot,feedback,sized,start,clearing⟩
  · intro e state
    cases state with
    | none => exact (registers e none).2
    | some i => exact (registers e (some i)).2
  · simp only [learnerPreprocessing,Polynomial.eval_add]
    simp only [Nat.zero_add,Nat.add_zero] at cost
    rw [Polynomial.eval_add] at startCost
    apply Nat.add_le_add _ (Nat.add_le_add startCost sizeCost)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (copy s hs hist) fits) reads) fields) cost

#print axioms historyExecution
end RestlessMatchings.NativeSolver
