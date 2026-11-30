import Mathlib.Tactic.Linarith
import OAI.Optimization.LinearProgramming.RAM.Basic

namespace RestlessMatchings.NativeSolver
open OAI.Optimization.LinearProgramming.RAM

/-- The only instruction which can install an arbitrary immediate natural in
    the address bank. Increment can grow an address by just one per step. -/
def addressLiteral : Instr → ℕ
  | .addrConst _ n => n
  | _ => 0

def programAddressBound : Program → ℕ
  | [] => 0
  | i :: rest => max (addressLiteral i) (programAddressBound rest)

end RestlessMatchings.NativeSolver
