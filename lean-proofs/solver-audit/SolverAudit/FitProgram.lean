import SolverAudit.MatrixTape
import SolverAudit.BinaryPrepare
import OAI.Computability.QuantumFactoring.BitStackListFlatten
import SolverAudit.Statements.FitProgram

namespace RestlessMatchings.NativeSolver.Binary.FitMachine
open OAI.ExactQuantumFactoring.BitStackProgram

namespace Address
end Address

namespace Check
end Check

namespace Cell
end Cell

theorem ticks_spec (g : Engine) (x : Source) : ticks g x ≤ (execute g).bound.eval (srcCode x).length ∧
    Runs (execute g).program (singletonStore (execute g).input (srcCode x))
      (singletonStore (execute g).output (solutionCode (g.result (rows x.1,cols x.1,(buildTape x).map normalizedValue))))
      (ticks g x) := ((execute g).runs x).choose_spec

end RestlessMatchings.NativeSolver.Binary.FitMachine
