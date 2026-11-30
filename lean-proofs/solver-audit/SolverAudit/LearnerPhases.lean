import SolverAudit.LearnerWidths
import SolverAudit.LearnerClearingSlot
import SolverAudit.LearnerModelTable
import SolverAudit.FitRegisters
import Proofs.RedrawRuntimePhaseBounds
import SolverAudit.Statements.LearnerPhases

namespace RestlessMatchings.NativeSolver
open OAI.ExactQuantumFactoring.BitStackProgram
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Planning BPM Polynomial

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
