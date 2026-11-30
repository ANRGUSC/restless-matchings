import SolverAudit.Statements.BinaryStep
import SolverAudit.Statements.Simulation

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.RAM (State scalarBound Trace start ratBits)

def frameBudget (n B h : ℕ) :=
  2*n + 2*h + 2*(h+1) + 2*(1+n*(8*B+2)) + (1+n*(2*n+2)) + 4

/-- The guard bounds the size of every representation on arbitrary inputs
    for the generic polynomial-time iterator. The solver trace stays inside
    it throughout. -/
abbrev Guarded := ℕ × Frame
def guardedCode : Guarded → List Bool := prodCode unaryCode frameCode
def guardedStep (p : List OAI.Optimization.LinearProgramming.RAM.Instr) (x : Guarded) : Guarded :=
  let next := Frame.step p x.2
  if (frameCode next).length ≤ x.1 then (x.1,next) else x

private noncomputable def guardedProgram (p : List OAI.Optimization.LinearProgramming.RAM.Instr) :
    P guardedCode guardedCode (guardedStep p) := by
  let limit := Procedure.first unaryCode frameCode
  let frame := Procedure.second unaryCode frameCode
  let next := (FrameCode.step p).comp frame
  let length := (Procedure.length.precompose frameCode).comp next
  let check := Procedure.unaryLe.comp (length.pair limit)
  exact (chooseIf check (limit.pair next) (Procedure.identity _)).congrFun (by
    intro x; simp [guardedStep,check,length,next,limit,frame,Function.comp_apply])

private theorem boundedIteration (p : List OAI.Optimization.LinearProgramming.RAM.Instr)
    (x : Guarded) (i : ℕ) :
    ((guardedStep p)^[i] x).1=x.1 ∧
    (frameCode ((guardedStep p)^[i] x).2).length ≤ max (frameCode x.2).length x.1 := by
  induction i with
  | zero => exact ⟨rfl,le_max_left _ _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    let y := (guardedStep p)^[i] x
    change (guardedStep p y).1 = x.1 ∧ _ ≤ _
    by_cases h : (frameCode (Frame.step p y.2)).length ≤ y.1
    · simpa [guardedStep,h,y] using
        And.intro ih.1 ((h.trans_eq ih.1).trans (le_max_right (frameCode x.2).length x.1))
    · simpa [guardedStep,h,y] using ih

noncomputable def guardedLoop (p : List OAI.Optimization.LinearProgramming.RAM.Instr) :
    P (prodCode unaryCode guardedCode) guardedCode (fun x => (guardedStep p)^[x.1] x.2) :=
  (guardedProgram p).iterate (Polynomial.C 4*(Polynomial.X+1)) (by
    intro n x i hi
    obtain ⟨h₁,h₂⟩ := boundedIteration p x i
    simp only [guardedCode,prodCode,pairBits_length,unaryCode,List.length_replicate,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,h₁]
    omega)

end RestlessMatchings.NativeSolver.Binary
