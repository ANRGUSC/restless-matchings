import SolverAudit.EngineExactPrices
import SolverAudit.BPMQueue
import Statements.BPMOrderReward
import Proofs.GraphInputTape
import Statements.CorrectedBPM
import SolverAudit.Statements.BPMStatement

namespace RestlessMatchings.NativeSolver.Binary
open Polynomial Planning Planning.BPMRuntime Planning.BPM CorrectedPricing
open scoped BigOperators

noncomputable def feedbackClock (b B : Polynomial ℕ) : Polynomial ℕ :=
  let W := (X+1)*(3*(b+B)+2)+5*(b+B)+4+X+2
  1+X*(28*W+19)+7*W+18+(X+2)*(20*W+12)

noncomputable def initialQueueClock (b B : Polynomial ℕ) : Polynomial ℕ :=
  let W := (X+1)*(3*(b+B)+2)+5*(b+B)+4+X+2
  2+X*(3*W+(X+1)*(W+4)+8)+X*(4*W+5)

end RestlessMatchings.NativeSolver.Binary
