import SolverAudit.PolicyEngine
import Statements.BPMRuntimeExtraction
import SolverAudit.Statements.PolicyWords

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram Planning.BPMRuntime

/-- Measured charge of the concrete bit program, including writing both
    fixed-width results. -/
noncomputable def wordTicks (g : Engine) (x : WordRequest) := ((wordOracle g).runs x).choose
theorem wordTicks_spec (g : Engine) (x : WordRequest) :
    wordTicks g x ≤ (wordOracle g).bound.eval (wordRequestCode x).length ∧
    Runs (wordOracle g).program (singletonStore (wordOracle g).input (wordRequestCode x))
      (singletonStore (wordOracle g).output (wordResultCode (asWords g x))) (wordTicks g x) :=
  ((wordOracle g).runs x).choose_spec

theorem wordRequest_width (w i m d : ℕ) (input : List ℚ) :
    (wordRequestCode (w,i,m,d,input)).length ≤
      16*(w+i+m+d+OAI.Optimization.LinearProgramming.RAM.totalBits input+1) := by
  have := (inputWidths m d input).2.2
  simp only [wordRequestCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
  omega

noncomputable def wordClock (g : Engine) : Polynomial ℕ :=
  (wordOracle g).bound.comp (Polynomial.C 16*(Polynomial.X+1))

theorem wordTicks_le (g : Engine) (w i m d : ℕ) (input : List ℚ) :
    wordTicks g (w,i,m,d,input) ≤
      (wordClock g).eval (w+i+m+d+OAI.Optimization.LinearProgramming.RAM.totalBits input) := by
  apply (wordTicks_spec g _).1.trans
  simpa [wordClock,Polynomial.eval_comp] using
    (Procedure.eval_nat_mono (p:=(wordOracle g).bound) (wordRequest_width w i m d input))

#print axioms wordTicks_spec
end RestlessMatchings.NativeSolver.Binary
