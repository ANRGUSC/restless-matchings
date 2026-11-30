import SolverAudit.Statements.BinaryMemory

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.RAM (Instr)

namespace FrameCode

noncomputable def putData {dst : Frame → ℕ} {value : Frame → ℚ}
    (d : P frameCode unaryCode dst) (v : P frameCode ratCode value) :
    P frameCode frameCode (fun f => f.putData (dst f) (value f)) :=
  make cap (Procedure.unarySuccessor.comp pc) tag (write 0 cap d v values) indices

noncomputable def putIndex {dst value : Frame → ℕ}
    (d : P frameCode unaryCode dst) (v : P frameCode unaryCode value) :
    P frameCode frameCode (fun f => f.putIndex (dst f) (value f)) :=
  make cap (Procedure.unarySuccessor.comp pc) tag values (write 0 cap d v indices)

noncomputable def setPC {dest : Frame → ℕ} (v : P frameCode unaryCode dest) :
    P frameCode frameCode (fun f => f.setPC (dest f)) := make cap v tag values indices

noncomputable def execute : (i : Instr) → P frameCode frameCode (Frame.execute i)
  | .const d q => putData (literal d) (Procedure.constant _ _ q)
  | .copy d a => putData (literal d) (data (literal a))
  | .add d a b => putData (literal d) (Procedure.ratAdd.comp ((data (literal a)).pair (data (literal b))))
  | .sub d a b => putData (literal d) (Procedure.ratSub.comp ((data (literal a)).pair (data (literal b))))
  | .mul d a b => putData (literal d) (Procedure.ratMul.comp ((data (literal a)).pair (data (literal b))))
  | .div d a b => putData (literal d) (Procedure.ratDiv.comp ((data (literal a)).pair (data (literal b))))
  | .load d a => putData (literal d) (data (index (literal a)))
  | .store a d => putData (index (literal a)) (data (literal d))
  | .addrConst d n => putIndex (literal d) (literal n)
  | .addrCopy d a => putIndex (literal d) (index (literal a))
  | .incr d a => putIndex (literal d) (Procedure.unarySuccessor.comp (index (literal a)))
  | .decr d a => putIndex (literal d) (Procedure.unaryPred.comp (index (literal a)))
  | .addrLoad d a => putIndex (literal d) (index (index (literal a)))
  | .addrStore a d => putIndex (index (literal a)) (index (literal d))
  | .branchLT a b yes no =>
      setPC ((chooseIf (ScalarOperation.lt.procedure.comp ((data (literal a)).pair (data (literal b))))
        (literal yes) (literal no)).congrFun (by intro f; simp [ScalarOperation.eval]))
  | .branchAddrLT a b yes no =>
      setPC ((chooseIf (Procedure.unaryLe.comp ((index (literal b)).pair (index (literal a))))
        (literal no) (literal yes)).congrFun (by
          intro f
          change (if decide (f.index b ≤ f.index a) then no else yes) =
            (if f.index a < f.index b then yes else no)
          by_cases h : f.index a < f.index b <;> simp_all [not_lt]))
  | .jump target => setPC (literal target)
  | .halt signal => make cap pc (literal (signal+1)) values indices

noncomputable def dispatch : (p : List Instr) → (n : ℕ) → P frameCode frameCode (Frame.dispatch p n)
  | [],_ => Procedure.identity _
  | i::rest,n =>
      (chooseIf (eqUnary pc (literal n)) (execute i) (dispatch rest (n+1))).congrFun (by
        intro f; simp [Frame.dispatch])

/-- This is a fixed Boolean-stack program for the full rational RAM instruction
    set. The code and its polynomial are chosen before the input register file. -/
noncomputable def step (p : List Instr) : P frameCode frameCode (Frame.step p) :=
  (chooseIf (eqUnary tag (literal 0)) (dispatch p 0) (Procedure.identity _)).congrFun (by
    intro f; simp [Frame.step])

end FrameCode
end RestlessMatchings.NativeSolver.Binary
