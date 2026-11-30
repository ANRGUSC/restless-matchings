import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Data.List.OfFn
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
import SolverAudit.Statements.FitLayout
import SolverAudit.Statements.FitProgram
import Statements.AverageSpan
import Statements.DesignatedCertificate
import Statements.Discount
import Statements.DyadicPrices
import Statements.Implementation.RedrawRuntimeBits
import Statements.OracleRegret
import Statements.RedrawPlanner
import Statements.RedrawRuntimeCover
import Statements.RedrawRuntimeFitTape
import Statements.RedrawRuntimeFitWords

namespace RestlessMatchings.NativeSolver.Binary.FitMachine
open OAI.ExactQuantumFactoring.BitStackProgram
open RedrawRuntime RedrawFit RedrawRegret Estimation

def ratWords (q : ℚ) : SignedPair := (decide (q.num < 0),q.num.natAbs.bits,q.den.bits)

noncomputable def sourceBudget : Polynomial ℕ := Polynomial.C 200*(Polynomial.X+1)^3
noncomputable def fitWork (g : Engine) : Polynomial ℕ := (execute g).bound.comp sourceBudget

def observedWords {s : ℕ} (x : Fin s) {q : ℕ} (ys : Steps (Fin s) q) :=
  RedrawRuntime.Binary.emitMatrix s.bits (List.ofFn fun i => List.ofFn fun j => (count i j x q ys).bits)

end RestlessMatchings.NativeSolver.Binary.FitMachine
