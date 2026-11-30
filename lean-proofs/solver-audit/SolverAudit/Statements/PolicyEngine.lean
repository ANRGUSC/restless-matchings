import SolverAudit.Statements.BinaryRegisters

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

end RestlessMatchings.NativeSolver.Binary
