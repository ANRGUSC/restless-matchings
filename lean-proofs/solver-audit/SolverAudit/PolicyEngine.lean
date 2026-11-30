import SolverAudit.BinaryRegisters

namespace RestlessMatchings.NativeSolver.Binary
open Matrix OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming (lpInput)
open OAI.Optimization.LinearProgramming.RAM (Program polyBound ratBits totalBits)
open CostedLP

/-- The instruction program and its four fixed polynomial parameters are
    shared across every fitting, pricing and policy-recovery call. -/
structure Engine where
  program : Program
  C : ℕ
  e : ℕ
  B : ℕ
  E : ℕ

namespace Engine

noncomputable abbrev result (g : Engine) := solve g.program g.C g.e g.B g.E
noncomputable abbrev machine (g : Engine) := solverProgram g.program g.C g.e g.B g.E
noncomputable abbrev clock (g : Engine) := bitBound g.machine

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

/-- Certificates, output widths, time, and the policy's RAM values all
    refer to the two vectors serialized by this same binary program. -/
def CertifiedCall (g : Engine) {m d : ℕ} (rows : I ≃ Fin m) (cols : V ≃ Fin d)
    (A : Matrix I V ℚ) (b : I → ℚ) (c : V → ℚ) (good : (V → ℚ) → Prop) : Prop :=
  let input := lpInput (A.submatrix rows.symm cols.symm) (b ∘ rows.symm) ++ List.ofFn (c ∘ cols.symm)
  let f := ramFrame g.program g.C g.e m d input
  let output := g.result (m,d,input)
  returns g.program g.C g.e g.B g.E rows cols A b c good ∧
  bitReturns g.machine g.clock rows cols A b c good ∧
  (∀ j, ratBits (readTable 0 output.1 (cols j)) ≤ polyBound g.B g.E (totalBits input)) ∧
  output = (readVectorList f 0 d, readVectorList f d m)

theorem certifiedCall (g : Engine) {m d : ℕ} (rows : I ≃ Fin m) (cols : V ≃ Fin d)
    (A : Matrix I V ℚ) (b : I → ℚ) (c : V → ℚ) (good : (V → ℚ) → Prop)
    (h : returns g.program g.C g.e g.B g.E rows cols A b c good) :
    g.CertifiedCall rows cols A b c good := by
  refine ⟨h,binaryRun _ _ _ _ _ _ h,binaryRunCoordinateWidth _ _ _ _ _ _ h,?_⟩
  obtain ⟨k,t,trace,time,width,_,halt,_⟩ := h
  exact readSameRegisters trace time width halt

structure Calls (g : Engine) : Prop where
  price : ∀ (S D : Type) [Fintype S] [Fintype D] [DecidableEq S]
      (m : Planning.LocalLP.Input S D) (c : ℚ), (∀ d, 1 ≤ m.age d) →
      (∀ i, m.reward i ≤ 1) → 0 ≤ c →
      ∀ (rows : Option (S × D) ≃ Fin (Fintype.card (Option (S × D))))
        (cols : Option S ≃ Fin (Fintype.card (Option S))),
      g.CertifiedCall rows cols (priceMatrix m c) (priceRhs m c) (minimize none)
        (fun x => Planning.LocalLP.LPFeasible m c (x none : ℝ) (fun j => (x (some j) : ℝ)) ∧
          ∀ w v, Planning.LocalLP.LPFeasible m c w v → (x none : ℝ) ≤ w)
  fit : ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
      (data : S → S → ℚ) (ρ p₀ : ℚ),
      (∃ (t : ℝ) (w : S → ℝ), RedrawFit.Regular ρ p₀ t w) →
      ∀ (rows : RedrawFit.Row S ≃ Fin (Fintype.card (RedrawFit.Row S)))
        (cols : RedrawFit.Var S ≃ Fin (Fintype.card (RedrawFit.Var S))),
      g.CertifiedCall rows cols (fitMatrix data ρ p₀) (fitRhs data ρ p₀)
        (minimize RedrawFit.radius) (fun x => RedrawFit.Optimal data ρ p₀ (fun j => (x j : ℝ)))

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
