import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact
import SolverAudit.Statements.FitLayout
import SolverAudit.Statements.GraphWords
import SolverAudit.Statements.PriceCoordinates
import Statements.AverageSpan
import Statements.DesignatedCertificate
import Statements.Discount
import Statements.Implementation.RedrawRuntime
import Statements.OracleRegret
import Statements.RedrawPlanner
import Statements.RedrawRuntimeEnvelope

namespace RestlessMatchings.NativeSolver
open OAI.Optimization.LinearProgramming.RAM
open RedrawRegret RedrawFit RedrawRuntime MainRegret Prediction Planning

/-- The observed fit is marshalled using the same row and column numbers
as the registers read by the statistical policy. -/
def learnerLayout {s : ℕ} {ρ p₀ : ℚ} (fit : Fit (Fin (s+1)) ρ p₀) (r : Fin (s+1) → ℚ)
    (hr : UnitTest (fun i => (r i:ℝ))) (D : ℕ) : Binary.PriceLayout s D where
  model := fittedPriceInput fit r D
  rows := priceRows (s+1) D
  cols := priceCols (s+1)
  age d := Nat.le_add_left 1 d.val
  reward i := by change r i ≤ 1; exact_mod_cast (show (r i : ℝ) ≤ 1 from (hr i).2)

end RestlessMatchings.NativeSolver
