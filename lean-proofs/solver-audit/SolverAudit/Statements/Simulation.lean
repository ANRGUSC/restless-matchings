import SolverAudit.Statements.Machine

namespace RestlessMatchings.NativeSolver.Binary
open OAI.Optimization.LinearProgramming.RAM

/-- One fixed number dominates all literal registers, targets, and tags in
    the source instruction. -/
def instructionSize : Instr → ℕ
  | .const d _ => d
  | .copy d a | .load d a | .store d a | .addrConst d a | .addrCopy d a
  | .incr d a | .decr d a | .addrLoad d a | .addrStore d a => d+a
  | .add d a b | .sub d a b | .mul d a b | .div d a b => d+a+b
  | .branchLT a b y n | .branchAddrLT a b y n => a+b+y+n
  | .jump n | .halt n => n

def programLiterals : Program → ℕ
  | [] => 0
  | i::p => max (instructionSize i) (programLiterals p)

def snapshot (n : ℕ) (s : State ℚ) : Frame :=
  (n,s.pc,s.output.elim 0 (fun t => t+1),(List.range n).map s.data,(List.range n).map s.index)

end RestlessMatchings.NativeSolver.Binary
