import SolverAudit.BinaryPrepare

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.RAM (Instr)

abbrev Solution := List ℚ × List ℚ
def solutionCode : Solution → List Bool := prodCode (listCode ratCode) (listCode ratCode)
abbrev OutputEnv := ℕ × ℕ × Frame
private def envCode : OutputEnv → List Bool := prodCode unaryCode (prodCode unaryCode frameCode)

def readVectorList (f : Frame) (start length : ℕ) : List ℚ :=
  (List.range length).map (fun i => f.data (start+i))

private noncomputable def extractRegisterBank {len offset : OutputEnv → ℕ}
    (length : P envCode unaryCode len) (start : P envCode unaryCode offset) :
    P envCode (listCode ratCode) (fun e => readVectorList e.2.2 (offset e) (len e)) := by
  let tail := Procedure.second unaryCode (prodCode unaryCode frameCode)
  let frame := (Procedure.second unaryCode frameCode).comp tail
  let ix := Procedure.first unaryCode envCode
  let env := Procedure.second unaryCode envCode
  let address := Procedure.unaryAdd.comp ((start.comp env).pair ix)
  let cell := read 0 address ((FrameCode.values.comp frame).comp env)
  exact (Procedure.tabulate (f := fun (e : OutputEnv) i => e.2.2.data (offset e + i))
    0 cell).comp (length.pair (Procedure.identity _))

noncomputable def solve (p : List Instr) (c e b l : ℕ) (x : Input) : Solution :=
  let f := compute p c e b l x
  (readVectorList f 0 x.2.1,readVectorList f x.2.1 x.1)

/-- Execute the binary simulator and serialize both certificates onto its
    output stack. All register lookups and output copying are charged. -/
noncomputable def solverProgram (p : List Instr) (c e b l : ℕ) :
    P inputCode solutionCode (solve p c e b l) := by
  let m := Procedure.first unaryCode (prodCode unaryCode (listCode ratCode))
  let d := (Procedure.first unaryCode (listCode ratCode)).comp
    (Procedure.second unaryCode (prodCode unaryCode (listCode ratCode)))
  let env := m.pair (d.pair (compiled p c e b l))
  let mr := Procedure.first unaryCode (prodCode unaryCode frameCode)
  let dr := (Procedure.first unaryCode frameCode).comp
    (Procedure.second unaryCode (prodCode unaryCode frameCode))
  let primal := extractRegisterBank dr (Procedure.constant _ _ 0)
  let dual := extractRegisterBank mr dr
  exact (primal.pair dual).comp env

theorem readVectorList_at (f : Frame) (o n : ℕ) (i : Fin n) :
    readTable 0 (readVectorList f o n) i = f.data (o+i) := by
  simp only [readVectorList,readTable,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa using i.isLt)]
  simp

#print axioms solverProgram
end RestlessMatchings.NativeSolver.Binary
