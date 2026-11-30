import SolverAudit.LearnerPhases
import SolverAudit.LearnerExplorationControl

namespace RestlessMatchings.NativeSolver
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Estimation Planning BPM

noncomputable def learnerDecisionPolynomial (g : Binary.Engine) : Polynomial ℕ :=
  explorationDecisionCost+queueStartPolynomial g+clearingStepPolynomial g+feedbackPolynomial g

def DecisionBounds (g : Binary.Engine) : Prop :=
  ∀ x, let cap := (learnerDecisionPolynomial g).eval x
    explorationDecisionCost.eval x ≤ cap ∧ (queueStartPolynomial g).eval x ≤ cap ∧
      (clearingStepPolynomial g).eval x ≤ cap ∧ (feedbackPolynomial g).eval x ≤ cap

theorem decisionBounds (g : Binary.Engine) : DecisionBounds g := by
  intro x cap
  simp only [cap,learnerDecisionPolynomial,Polynomial.eval_add]
  omega

/-- Uniform regret and counted computation of the same policy, for the
same fixed native engine at each possible observed history. -/
def NativePriorityLearner (g : Binary.Engine) (calls : g.Calls) : Prop := DecisionBounds g ∧
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n) (S : ℕ) (p₀ ρ : ℚ),
    0 < S → 0 < p₀ → 0 ≤ ρ → ρ < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ s : Edge m n → ℕ, (∀ e, s e+1 ≤ S) →
    ∀ (valid : ∀ e, ∃ t w, Regular ρ p₀ t (w : Fin (s e+1) → ℝ))
      (r : ∀ e, Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ))) (T : ℕ), 0 < T →
    let q := (executableCover n T).1
    let D := (executableCutoff ρ.num.natAbs ρ.den T).1
    let fitter := fun e a => nativeFitVector g calls a ρ p₀ (valid e)
    let fitted := fun (hist : Data (fun e => Fin (s e+1)) q) e =>
      (fitter e (RedrawRuntime.Binary.preparedMatrix (s e+1).bits (observedCounts hist e))).fit
    ∃ make : ∀ u, PriorityPlan s u r hr D T (fun e => nativeLearnerPrice g calls (u e) (r e) (hr e)),
      (∀ reward, (∀ e i, scalarDigits (r e i) ≤ reward) → RunningExploration m n S reward T hmn ρ p₀ ∧ ∀ hist,
        HistoryExecution (S:=S) (R:=reward) hmn g calls s valid r hr hist (make (fitted hist))) ∧
      ∀ (P : Kernel (fun e => Fin (s e+1))) (θ : Edge m n → ℝ) (w : (e : Edge m n) → Fin (s e+1) → ℝ),
      (∀ e, Regular ρ p₀ (θ e) (w e)) → (∀ e i j, probability (P e i) (· = j) = entry (θ e) (w e) i j) →
      ∀ (prior : (e : Edge m n) → Law (Fin (s e+1)))
        (v : Horizon.Optimum (CCM.horizonModel (informationModel (design prior (fun e i => (r e i:ℝ))) P))),
      v.value T (fun _ => .unseen 0)/3 - correctedReward hmn P prior (fun e i => (r e i:ℝ)) hr
        T q D fitted (fun hist => (make (fitted hist)).policy) ≤ C*correctedGrowth T

theorem nativePriorityLearner (g : Binary.Engine) (calls : g.Calls) : NativePriorityLearner g calls := by
  refine ⟨decisionBounds g,?_⟩
  intro m n _ _ hmn S p₀ ρ hS hp h0 h1
  obtain ⟨C,pos,regret⟩ := priorityLearnerReward m n hmn S p₀ ρ hS hp h0 h1
  refine ⟨C,pos,?_⟩
  intro s size valid r hr T hT q D fitter fitted
  let solve := fun (u : ∀ e, Fit (Fin (s e+1)) ρ p₀) e => nativeLearnerPrice (D:=D) g calls (u e) (r e) (hr e)
  obtain ⟨make,reward⟩ := regret s size r hr T hT fitter solve
  refine ⟨make,?_,reward⟩
  intro b bits
  refine ⟨runningExploration _ _ _ _ _ hmn _ _,?_⟩
  intro hist
  apply historyExecution hmn g calls s size h0 h1 hT valid r hr hist
  exact planExecution g calls m n S b T hmn ρ p₀ hp h0 h1 hT s size r hr bits (fitted hist)
    (fitRegisterWidth g calls S T s size ρ p₀ valid hist) (make (fitted hist))

#print axioms nativePriorityLearner
end RestlessMatchings.NativeSolver
