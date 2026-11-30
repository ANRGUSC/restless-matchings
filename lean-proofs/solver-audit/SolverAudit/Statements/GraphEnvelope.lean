import SolverAudit.Statements.GraphWords
import Statements.PricingEnvelope

namespace RestlessMatchings.NativeSolver.Binary
open Polynomial OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.RAM Planning.BPMRuntime

noncomputable def engineEnvelope (g : Engine) (precision : Polynomial ℕ) : PricingEnvelope :=
  pricingEnvelope precision (C g.B*(X+1)^g.E) normalizeWords.bound (rawWordClock g) (rawClock g)

abbrev LaneInput := ℕ × ℕ × ℕ
def laneInputCode : LaneInput → List Bool := prodCode unaryCode (prodCode unaryCode unaryCode)
def laneSizes (B : Polynomial ℕ) (x : LaneInput) : ℕ × ℕ :=
  let w := (x.2.1+4)*(B.eval x.1+1)+2
  (w,(x.2.2+3)*(3*w+1)+3)

/-- Compile the fixed polynomial and evaluate both dynamic lane widths on
    the three source counters (field bound, edge count, vertex count). -/
noncomputable def sizeLanes (B : Polynomial ℕ) :
    P laneInputCode (prodCode unaryCode unaryCode) (laneSizes B) := by
  let field := Procedure.first unaryCode (prodCode unaryCode unaryCode)
  let counts := Procedure.second unaryCode (prodCode unaryCode unaryCode)
  let edges := (Procedure.first unaryCode unaryCode).comp counts
  let vertices := (Procedure.second unaryCode unaryCode).comp counts
  let k := fun n => Procedure.constant laneInputCode unaryCode n
  let b := (evalUnaryPolynomial B).comp field
  let w := Procedure.unaryAdd.comp ((Procedure.unaryMul.comp
    ((Procedure.unaryAdd.comp (edges.pair (k 4))).pair
     (Procedure.unaryAdd.comp (b.pair (k 1))))).pair (k 2))
  let wide := Procedure.unaryAdd.comp ((Procedure.unaryMul.comp
    ((Procedure.unaryAdd.comp (vertices.pair (k 3))).pair
     (Procedure.unaryAdd.comp ((Procedure.unaryMul.comp ((k 3).pair w)).pair (k 1))))).pair (k 3))
  exact w.pair wide

noncomputable def laneSizeClock (B : Polynomial ℕ) :=
  (sizeLanes B).bound.comp (Polynomial.C 5*Polynomial.X+2)
noncomputable def laneSizeTicks (B : Polynomial ℕ) (h e n : ℕ) :=
  ((sizeLanes B).runs (h,e,n)).choose

end RestlessMatchings.NativeSolver.Binary
