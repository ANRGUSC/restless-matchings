import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact
import SolverAudit.Statements.GraphEnvelope
import Statements.AverageSpan
import Statements.DesignatedCertificate
import Statements.Discount
import Statements.Implementation.RedrawRuntimeBits
import Statements.OracleRegret
import Statements.PriceLoopSetup
import Statements.RedrawPlanner

namespace RestlessMatchings.NativeSolver.Binary
open Polynomial Planning Planning.BPMRuntime CorrectedPricing

noncomputable def engineLane (g : Engine) (precision : Polynomial ℕ) (h e : ℕ) :=
  (e+4)*((engineEnvelope g precision).outputWidth.eval h+1)+2

/-- A final LP may have to consume two numerators read from the completed
    word loop. Its precision can depend on the already-computed word width
    without changing the precision of any earlier iteration. -/
noncomputable def finalQuerySize (g : Engine) (pr : Polynomial ℕ) : Polynomial ℕ :=
  X+(engineEnvelope g pr).lane+2

/-- Copy the little-endian source cells into a fixed-width lane, padding
    missing cells by zero. The cost includes each source inspection and
    destination write. -/
def loadLane : (w : ℕ) → List Bool → Word w × ℕ
  | 0,_ => (.nil,1)
  | w+1,xs =>
    let t := loadLane w xs.tail
    (.cons (xs.headD false) t.1,t.2+4)

/-- The loop consumes the supplied unary clock one cell at a time. Its
    branch and control costs coincide with those in the priced loop. -/
def timedCellLoop {S : Type} (pass : S → Bool × S × ℕ) : List Bool → S → Option S × ℕ
  | [],s => let (ok,_,c) := pass s; (if ok then some s else none,c+2)
  | _::xs,s => let (ok,t,c) := pass s
                if ok then (some s,c+2) else
                  let (out,rest) := timedCellLoop pass xs t
                  (out,c+rest+2)

noncomputable def engineGraphRunSetup {u v e : ℕ} {s d : Fin e → ℕ}
    (g : Engine) (calls : g.Calls) (precision : Polynomial ℕ) (h : ℕ)
    (setup : PriceSetup) (tolerance : List Bool) (left : Fin e → Fin u) (right : Fin e → Fin v)
    (mask : Fin (u+v) → Fin e → Bool) (a : ∀ j, PriceLayout (s j) (d j)) :
    Option (Vector (Word (engineLane g precision h e)) (u+v)) × ℕ :=
  let n := u+v
  let w := engineLane g precision h e
  let W := (n+3)*(3*w+1)+3
  let b := (engineEnvelope g precision).queryWidth.eval h
  let z := loadLane w []
  let o := loadLane w [true]
  let L := loadLane w setup.lipschitz
  let grid := loadLane w setup.grid
  let rz := loadLane W []
  let ro := loadLane W [true]
  let H := loadLane W (List.replicate w false ++ [true])
  let tol := loadLane W tolerance
  let oracle := edgeAnswerWords (fun j => (a j).answer g calls) (fun j => (a j).work g b)
  let pass := bipartiteSharedPass z.1 o.1 L.1 grid.1 rz.1 ro.1 H.1 tol.1 left right mask oracle
  let out := timedCellLoop pass setup.fuel (Vector.replicate n z.1)
  let setupCost := z.2+o.2+L.2+grid.2+rz.2+ro.2+H.2+tol.2+2*w+2+n*(w+1)+2
  (out.1,out.2+setupCost)

end RestlessMatchings.NativeSolver.Binary
