import SolverAudit.BinaryRegisters
import SolverAudit.Statements.PolicyEngine

namespace RestlessMatchings.NativeSolver.Binary
open Matrix OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming (lpInput)
open OAI.Optimization.LinearProgramming.RAM (Program polyBound ratBits totalBits)
open CostedLP

namespace Engine

/-- One measured cost for calls that retain both full certificates, as
    needed for the final local potentials and fitted model. -/
noncomputable def ticks (g : Engine) (x : Input) : ℕ := (g.machine.runs x).choose
theorem ticks_spec (g : Engine) (m d : ℕ) (input : List ℚ) :
    g.ticks (m,d,input) ≤ g.clock.eval (m+d+totalBits input) ∧
    Runs g.machine.program (singletonStore g.machine.input (inputCode (m,d,input)))
      (singletonStore g.machine.output (solutionCode (g.result (m,d,input)))) (g.ticks (m,d,input)) := by
  obtain ⟨size,run⟩ := (g.machine.runs (m,d,input)).choose_spec
  refine ⟨size.trans ?_,run⟩
  simpa [clock,bitBound,Polynomial.eval_comp] using
    (Procedure.eval_nat_mono (p:=g.machine.bound) (inputWidths m d input).2.2)

variable {I V : Type} [Fintype I] [Fintype V]

theorem certifiedCall (g : Engine) {m d : ℕ} (rows : I ≃ Fin m) (cols : V ≃ Fin d)
    (A : Matrix I V ℚ) (b : I → ℚ) (c : V → ℚ) (good : (V → ℚ) → Prop)
    (h : returns g.program g.C g.e g.B g.E rows cols A b c good) :
    g.CertifiedCall rows cols A b c good := by
  refine ⟨h,binaryRun _ _ _ _ _ _ h,binaryRunCoordinateWidth _ _ _ _ _ _ h,?_⟩
  obtain ⟨k,t,trace,time,width,_,halt,_⟩ := h
  exact readSameRegisters trace time width halt

end Engine

theorem engineExists (h : PricingAndFittingRuns) : ∃ g : Engine, g.Calls := by
  obtain ⟨p,C,e,B,E,pr,ft⟩ := h
  let g := Engine.mk p C e B E
  refine ⟨g,⟨?_,?_⟩⟩
  · intro S D _ _ _ m c age reward charge rows cols
    exact g.certifiedCall _ _ _ _ _ _ (pr S D m c age reward charge rows cols)
  · intro S _ _ _ data ρ p₀ reg rows cols
    exact g.certifiedCall _ _ _ _ _ _ (ft S data ρ p₀ reg rows cols)

noncomputable def fixedEngine (h : PricingAndFittingRuns) : Engine := (engineExists h).choose
theorem fixedEngine_calls (h : PricingAndFittingRuns) : (fixedEngine h).Calls :=
  (engineExists h).choose_spec

#print axioms fixedEngine_calls
end RestlessMatchings.NativeSolver.Binary
