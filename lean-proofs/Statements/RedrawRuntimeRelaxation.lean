import Statements.RedrawRuntime

namespace RestlessMatchings.RedrawRuntime

/-- A natural bound in the *numerical* relaxation time, the parameter
permitted in the learner's bit-polynomial running time. -/
def NumericalCutoff : Prop :=
  ∀ a b T : ℕ, a < b → 0 < T →
    let Λ := (1 - (a:ℝ)/b)⁻¹
    (executableCutoff a b T).1 ≤ 1+⌈Λ⌉₊*Nat.clog 2 (2*T)

noncomputable def relaxationBudget (ρ : ℚ) (T : ℕ) : ℕ :=
  1+⌈(1-(ρ:ℝ))⁻¹⌉₊*Nat.clog 2 (2*T)

end RestlessMatchings.RedrawRuntime
