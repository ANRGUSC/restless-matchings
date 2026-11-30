import SolverAudit.Statements.BinarySolver

namespace RestlessMatchings.NativeSolver.Binary
open OAI.Optimization.LinearProgramming.RAM

/-- The finite RAM evaluation used by the paper policy. Its smaller memory
    capacity and its instruction clock need only the matrix dimensions. -/
def ramFrame (p : Program) (C e m d : ℕ) (input : List ℚ) : Frame :=
  let fuel := polyBound C e (m+d)
  let cap := 1+programLiterals p+programAddressBound p+m+d+fuel
  (Frame.step p)^[fuel] (snapshot cap (start [m,d] input))

end RestlessMatchings.NativeSolver.Binary
