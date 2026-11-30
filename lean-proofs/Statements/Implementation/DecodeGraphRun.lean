import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Contracting
import Statements.BPMRuntimeLoop
import Statements.BinaryGraphDecoder
import Statements.Implementation.BPMRuntimeRows
import Statements.Implementation.LocalPriceLP
import Statements.Implementation.RedrawCutoff

namespace RestlessMatchings.CorrectedPricing
open Planning.BPMRuntime

def widenWords {w} (W : ℕ) : List (Word w) → List (Word W) × ℕ
  | [] => ([],1)
  | a::xs =>
    let (b,c) := resizeWord W a
    let (ys,d) := widenWords W xs
    (b::ys,c+d+2)

/-- Widen the actual stopped graph state into the continued-fraction decoder.
The output is a list of encoded rational pairs, one for each vertex. -/
def decodeGraphWords {n w} (P : ℕ) (J : ℕ) (grid : Word w) (xs : Vector (Word w) n) :=
  let B := w+P
  let W := 4*B+4
  let (d,c₁) := resizeWord W grid
  let (as,c₂) := widenWords W xs.toList
  let (out,c₃) := decodeVertices (Word.ofNat W 1) (Word.ofNat W 4) d (Word.ofNat W J) as
  (out,c₁+c₂+c₃+3*W+4)

end RestlessMatchings.CorrectedPricing
