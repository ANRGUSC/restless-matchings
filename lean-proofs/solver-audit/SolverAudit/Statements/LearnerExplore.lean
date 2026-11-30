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
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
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
import Statements.Implementation.BPMRuntimeRows
import Statements.Implementation.LocalPriceLP
import Statements.Implementation.RedrawCutoff
import Statements.Implementation.RedrawLP
import Statements.OracleRegret
import Statements.RedrawPlanner
import Statements.RedrawRuntimeAssignments
import Statements.RedrawRuntimeCounters
import Statements.RedrawRuntimeEnvelope
import Statements.RedrawRuntimeQueue

namespace RestlessMatchings.NativeSolver
open Polynomial Planning.BPMRuntime RedrawRuntime RedrawRegret MainRegret

noncomputable def exploreSlotPolynomial : Polynomial ℕ :=
  let w : Polynomial ℕ := X+2
  let table := 1+X^2*(4*X+2*(1+X)+9)
  2+X^2*(table+3)+49*w+9+(1+X*(37*w+8))

/-- Retain the full previous count table on unobserved edges and charge
each active scan as well as dispatch on every possible edge. -/
noncomputable def streamCounts {m n} (s : MainRegret.Edge m n → ℕ)
    (c : ∀ e, Fin (s e+1) → Fin (s e+1) → ℕ)
    (a : ∀ e, Option (Fin (s e+1) × Fin (s e+1))) (e : MainRegret.Edge m n) :=
  match a e with
  | none => (RedrawRuntime.Binary.countTable (c e),1)
  | some (j,k) => RedrawRuntime.Binary.observe j.val.bits k.val.bits (RedrawRuntime.Binary.countTable (c e))

def ExplorationAt (m n S R T : ℕ) [NeZero n] (hmn : m ≤ n) (ρ p₀ : ℚ) : Prop :=
  let x := learnerInputSize m n S R T ρ p₀
  let w := x+2
  let N := Word.ofNat w n
  let ix := fun i : Fin m => Word.ofNat w i.val
  (∀ (block : Fin n), let out := assignmentWords N (Word.ofNat w block.val) ((List.finRange m).map ix)
    out.1.map Word.value=(List.finRange m).map (fun i => (Regret.channel hmn i block).val) ∧
    ∀ (s : MainRegret.Edge m n → ℕ), (∀ e, s e+1≤S) →
    ∀ (c : ∀ e, Fin (s e+1) → Fin (s e+1) → ℕ), (∀ e i j, c e i j ≤ (executableCover n T).1) →
    ∀ (a : ∀ e, Option (Fin (s e+1) × Fin (s e+1))),
      (∀ e, (streamCounts s c a e).1=RedrawRuntime.Binary.countTable
        (fun i j => c e i j+if a e=some (i,j) then 1 else 0)) ∧
      1+(∑ e, ((streamCounts s c a e).2+3))+out.2 ≤ exploreSlotPolynomial.eval x) ∧
  (∀ e : MainRegret.Edge m n,
    let block := clearingBlock N (ix e.1) (Word.ofNat w e.2.val)
    let out := assignmentWords N block.1 ((List.finRange m).map ix)
    block.1.value=(coverIndex hmn e).val ∧
    out.1.map Word.value=(List.finRange m).map (fun i => (coveringAssignment hmn e i).val) ∧
    block.2+out.2 ≤ exploreSlotPolynomial.eval x)

end RestlessMatchings.NativeSolver
