import Statements.RedrawRuntimeExecution
import Statements.RedrawRuntimeModelBits
import Statements.RedrawRuntimeRelaxation
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace RestlessMatchings.RedrawRuntime
open Polynomial RedrawFit

/-- The common size bound includes the numerical relaxation time and the
binary length of the horizon, as in the computational claim. -/
noncomputable def learnerInputSize (m n S reward T : ℕ) (ρ p₀ : ℚ) : ℕ :=
  m+n+S+reward+scalarDigits ρ+scalarDigits p₀+⌈(1-(ρ:ℝ))⁻¹⌉₊+Nat.clog 2 (2*T)

noncomputable def learnerLayoutPolynomial (B E : ℕ) : Polynomial ℕ :=
  let x : Polynomial ℕ := X
  let R := 3*x^2+2*x+4
  let V := x^2+x+2
  let tape := (R*V+R+V)*(9+6*x)
  let scalar := x+3+2*C B*(tape+1)^E
  let D := 1+x*x
  x+x*x+D+(D+2)*scalar+D+2

/-- Uniform input to the graph-price complexity theorem, including every
fitted model field and every edge of the observed matching graph. -/
def LearnerLayoutBound : Prop :=
  ∀ (m n S reward T B E : ℕ) (ρ p₀ : ℚ), 0 ≤ ρ → ρ < 1 → 0 < T →
    let x := learnerInputSize m n S reward T ρ p₀
    let h := (learnerLayoutPolynomial B E).eval x
    let D := (executableCutoff ρ.num.natAbs ρ.den T).1
    let R := 3*S^2+2*S+4
    let V := S^2+S+2
    let tape := (R*V+R+V)*fitScalarBudget S T ρ p₀
    m+n ≤ h ∧ m*n ≤ h ∧ n ≤ h ∧ S ≤ h ∧ D ≤ h ∧ Nat.clog 2 (2*T) ≤ h ∧
    ∀ {I : Type} [Fintype I] {s : I → ℕ} (fit : (e : I) → Fit (Fin (s e)) ρ p₀),
      outputWidth fit ≤ B*(tape+1)^E → ∀ e j,
      modelFieldWidth (reward+3+2*B*(tape+1)^E) D ≤ h ∧
      scalarDigits (fit e).persistence ≤ reward+3+2*B*(tape+1)^E ∧
      scalarDigits ((fit e).weights j) ≤ reward+3+2*B*(tape+1)^E

end RestlessMatchings.RedrawRuntime
