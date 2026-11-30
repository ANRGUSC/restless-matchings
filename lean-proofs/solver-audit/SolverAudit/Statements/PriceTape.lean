import SolverAudit.Statements.MatrixTape
import SolverAudit.Statements.PriceInput
import SolverAudit.Statements.PriceMarshal

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming
open CostedLP Planning Planning.BPMRuntime

def coefficientColumn {s} : Option (Fin (s+1)) → LPColumn s
  | none => .price
  | some j => .state j

def objectiveWord {s} (j : Option (Fin (s+1))) : SignedPair :=
  if j.isNone then (true,[true],[true]) else (false,[],[true])

def priceTapeCells {s d R V} (b : ℕ) (m : LocalLP.Input (Fin (s+1)) (Fin d)) (q : ℚ)
    (rows : Option (Fin (s+1) × Fin d) ≃ Fin R) (cols : Option (Fin (s+1)) ≃ Fin V) :
    List (SignedPair × ℕ) :=
  lpInput (fun i j => matrixSignedInput b m q (rows.symm i) (coefficientColumn (cols.symm j)))
    (fun i => matrixSignedInput b m q (rows.symm i) .rhs) ++
      List.ofFn fun j => (objectiveWord (cols.symm j),6)

end RestlessMatchings.NativeSolver.Binary
