import SolverAudit.BinaryPrepare
import SolverAudit.Statements.BinaryOutput

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.RAM (Instr)

theorem readVectorList_at (f : Frame) (o n : ℕ) (i : Fin n) :
    readTable 0 (readVectorList f o n) i = f.data (o+i) := by
  simp only [readVectorList,readTable,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa using i.isLt)]
  simp

#print axioms solverProgram
end RestlessMatchings.NativeSolver.Binary
