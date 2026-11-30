import Statements.CostedLPBridge
import Statements.RedrawRuntime
import Statements.CoverSearch

namespace RestlessMatchings.RedrawRuntime
open RedrawFit RedrawRegret

/-- Scalar size used by the rational RAM solver. -/
def scalarDigits (a : ℚ) : ℕ := 3 + a.num.natAbs.log2 + a.den.log2

def tapeDigits (xs : List ℚ) : ℕ := (xs.map scalarDigits).sum

/-- Row-major matrix, right-hand side, and objective, in the solver's order. -/
def fitTape {s R V : ℕ} (ρ p₀ : ℚ) (data : Fin s → Fin s → ℚ)
    (rows : Row (Fin s) ≃ Fin R) (cols : Var (Fin s) ≃ Fin V) : List ℚ :=
  (List.ofFn fun i => List.ofFn fun j =>
    CostedLP.fitMatrix data ρ p₀ (rows.symm i) (cols.symm j)).flatten ++
  List.ofFn (CostedLP.fitRhs data ρ p₀ ∘ rows.symm) ++
  List.ofFn (CostedLP.minimize radius ∘ cols.symm)

def fitScalarBudget (s T : ℕ) (ρ p₀ : ℚ) : ℕ :=
  9 + scalarDigits ρ + scalarDigits p₀ + 2*(s+Nat.clog 2 (2*T))

/-- For all possible observations, bound the actual reduced rational
encoding supplied to the native solver, including every matrix cell. -/
def FittingInputTapeSize : Prop :=
  ∀ (s n T : ℕ) [NeZero s] (ρ p₀ : ℚ), 0 < n →
    let q := (executableCover n T).1
    ∀ (x : Fin s) (ys : Estimation.Steps (Fin s) q),
    let R := 3*s^2+2*s+4
    let V := s^2+s+2
    ∀ (rows : Row (Fin s) ≃ Fin R) (cols : Var (Fin s) ≃ Fin V),
    let tape := fitTape ρ p₀ (uniformEmpirical x q ys) rows cols
    tape.length = R*V+R+V ∧
    (∀ a ∈ tape, scalarDigits a ≤ fitScalarBudget s T ρ p₀) ∧
    tapeDigits tape ≤ (R*V+R+V) * fitScalarBudget s T ρ p₀

end RestlessMatchings.RedrawRuntime
