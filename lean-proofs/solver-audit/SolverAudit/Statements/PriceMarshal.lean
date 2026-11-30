import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import SolverAudit.Statements.PolicyWords
import SolverAudit.Statements.SignedWords
import Statements.BPMRuntimeMarshal
import Statements.Implementation.BPMRuntimeMatrix
import Statements.Implementation.LocalPriceLP

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open Planning Planning.BPMRuntime

def matrixSignedInput {s d} (b : ℕ) (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c : ℚ)
    (r : Option (Fin (s+1) × Fin d)) (j : LPColumn s) : SignedPair × ℕ :=
  let B := matrixFieldWidth s b
  let w := B+2
  let (frac,math) := matrixWord b m c r j
  let (sign,convert) := signedParts (Word.ofNat w (2^(B+1))) frac
  ((sign.1,wordCells sign.2.1,wordCells sign.2.2),math+convert+4*w+5)

end RestlessMatchings.NativeSolver.Binary
