import SolverAudit.Statements.EngineGraphLoop
import SolverAudit.Statements.RedrawLayout
import Statements.Implementation.BPMRuntimeOutput
import Statements.Implementation.RedrawRuntimePolicy
import Statements.RedrawRuntimeDegree
import Statements.RedrawRuntimePriorityPlan

namespace RestlessMatchings.NativeSolver
open Polynomial OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.RAM
open Planning MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction CostedLP

/-- A fitting oracle whose coordinates are exactly the serialized result
of the selected bit machine. Existence of a regular model is independent
of the empirical rows. -/
noncomputable def nativeFitVector (g : Binary.Engine) (calls : g.Calls) {s : ℕ} [NeZero s]
    (a : Fin s → Fin s → ℚ) (ρ p₀ : ℚ) (valid : ∃ t w, Regular ρ p₀ t (w : Fin s → ℝ)) :
    CertifiedFitVector a ρ p₀ := by
  let rows := fitRows s
  let cols := fitCols s
  let result := g.result (Fintype.card (Row (Fin s)),Fintype.card (Var (Fin s)),fitTape ρ p₀ a rows cols)
  refine ⟨fun j => Binary.readTable 0 result.1 (cols j),fun i => Binary.readTable 0 result.2 (rows i),?_⟩
  obtain ⟨_,_,_,_,_,cert,_⟩ := (calls.fit _ a ρ p₀ valid rows cols).2.1
  exact cert

noncomputable def nativeLearnerPrice (g : Binary.Engine) (calls : g.Calls) {s D : ℕ} {ρ p₀ : ℚ}
    (u : Fit (Fin (s+1)) ρ p₀) (r : Fin (s+1) → ℚ) (hr : UnitTest (fun i => (r i:ℝ)))
    (z : ℚ) (hz : 0 ≤ z) : EdgeOptimum (fittedPriceInput u r D) z := by
  let a := (learnerLayout u r hr D).answer g calls z hz
  exact ⟨a.x,a.y,a.correct⟩

end RestlessMatchings.NativeSolver
