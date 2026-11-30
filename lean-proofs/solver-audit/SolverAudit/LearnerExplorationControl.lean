import SolverAudit.LearnerClock
import SolverAudit.LearnerRecorder
import SolverAudit.Statements.LearnerExplorationControl

namespace RestlessMatchings.NativeSolver
open RedrawRuntime RedrawRegret Planning.BPMRuntime MainRegret Polynomial

theorem runningExploration (m n S R T : ℕ) [NeZero n] (hmn : m ≤ n) (ρ p₀ : ℚ) :
    RunningExploration m n S R T hmn ρ p₀ := by
  unfold RunningExploration
  intro x w q
  have timing := coverControl m n S R T ρ p₀
  have record := recordedExploration m n S R T hmn ρ p₀
  refine ⟨timing,record,?_⟩
  intro t block k live sample time cursor tick assignment
  have step := timing t block.val k live.le block.isLt.le sample time
  have assn := (record.1.1 block).1
  refine ⟨step.1.trans (by simp [live.ne,block.isLt.ne]),assn,?_⟩
  intro s size state old c past input update
  have work := (record.2 block s size state old c past).2.2
  rw [explorationDecisionCost,Polynomial.eval_add]
  exact Nat.add_le_add step.2.2 work

#print axioms runningExploration
end RestlessMatchings.NativeSolver
