import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Int.Star
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Statements.BPMRuntimeDeploy
import Statements.BPMRuntimeWordLP
import Statements.CorrectedPricingEncoding
import Statements.Implementation.BPMRuntimeMatrix
import Statements.Implementation.BPMRuntimeOutput
import Statements.Implementation.DecodeGraphRun
import Statements.InitializedGraphPrice
import Statements.PricePrecision
import Statements.PricingEnvelope

namespace RestlessMatchings.Planning.BPMRuntime
open BPM CorrectedPricing Matrix
open scoped BigOperators

/-- Empty vertex lists have an empty price table. Otherwise run the decoder
on the word vector that the fixed-point search actually returned. -/
def stoppedTable {n w} (P J : ℕ) (grid : Word w) (out : Option (Vector (Word w) n)) :=
  if n=0 then ([],1) else
    match out with
    | none => ([],1)
    | some xs => decodeGraphWords P J grid xs

end RestlessMatchings.Planning.BPMRuntime
