import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact
import Statements.AverageSpan
import Statements.DesignatedCertificate
import Statements.Discount
import Statements.DyadicPrices
import Statements.Implementation.CostedLPBridge
import Statements.Implementation.RedrawCutoff
import Statements.Implementation.RedrawLP
import Statements.OracleRegret
import Statements.RedrawPlanner
import Statements.RedrawRuntimePriority
import Statements.RedrawRuntimeSolver

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM Estimation RedrawFit CostedLP

variable {S : Type} [Fintype S] [Nonempty S] [DecidableEq S] {data : S → S → ℚ} {ρ p₀ : ℚ}

/-- Read theta and weight coordinates from the actual optimizer. No
selection from a nonempty set of nearest fits is involved. -/
def CertifiedFitVector.fit (out : CertifiedFitVector data ρ p₀) : Fit S ρ p₀ where
  persistence := out.point theta
  weights := fun j => out.point (weight j)
  regular := (decodeOptimal data ρ p₀ _ (fitOutput data ρ p₀ out.optimal)).1

end RestlessMatchings.RedrawRegret
