import SolverAudit.BPMComplete
import OAI.Optimization.LinearProgramming.Optimization

namespace RestlessMatchings.NativeSolver

theorem nativeBPM : Binary.NativeBPMStatement := by
  let math := applications OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  exact ⟨Planning.BPM.correctedBPMReward,Binary.fixedEngine math,Binary.fixedEngine_calls math,
    _,_,Binary.executableBPM _ _⟩

#print axioms nativeBPM
end RestlessMatchings.NativeSolver
