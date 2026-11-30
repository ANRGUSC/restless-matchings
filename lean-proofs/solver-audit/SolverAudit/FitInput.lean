import OAI.Optimization.LinearProgramming.Specification
import Proofs.RedrawRuntimeFitTape

namespace RestlessMatchings.NativeSolver
open OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.RAM
open RedrawRuntime RedrawRegret RedrawFit CostedLP

theorem nativeFitTape {s R V : ℕ} (ρ p₀ : ℚ) (data : Fin s → Fin s → ℚ)
    (rows : Row (Fin s) ≃ Fin R) (cols : Var (Fin s) ≃ Fin V) :
    lpInput ((fitMatrix data ρ p₀).submatrix rows.symm cols.symm)
      (fitRhs data ρ p₀ ∘ rows.symm) ++ List.ofFn (minimize radius ∘ cols.symm) =
    fitTape ρ p₀ data rows cols := rfl

theorem nativeFitBits (xs : List ℚ) : totalBits xs = tapeDigits xs := rfl

/-- Bound on the native optimizer's actual input size for every possible
observed exploration history, including histories with empty rows. -/
theorem nativeFittingInputSize
    (s n T : ℕ) [NeZero s] (ρ p₀ : ℚ) (hn : 0 < n) (x : Fin s)
    (ys : Estimation.Steps (Fin s) (executableCover n T).1)
    (rows : Row (Fin s) ≃ Fin (3*s^2+2*s+4)) (cols : Var (Fin s) ≃ Fin (s^2+s+2)) :
    let data := uniformEmpirical x (executableCover n T).1 ys
    let input := lpInput ((fitMatrix data ρ p₀).submatrix rows.symm cols.symm)
      (fitRhs data ρ p₀ ∘ rows.symm) ++ List.ofFn (minimize radius ∘ cols.symm)
    let R := 3*s^2+2*s+4
    let V := s^2+s+2
    totalBits input ≤ (R*V+R+V)*(9+ratBits ρ+ratBits p₀+2*(s+Nat.clog 2 (2*T))) :=
  (fittingInputTapeSize s n T ρ p₀ hn x ys rows cols).2.2

#print axioms nativeFittingInputSize

def fittingTapeBudget (s T : ℕ) (ρ p₀ : ℚ) :=
  let R := 3*s^2+2*s+4
  let V := s^2+s+2
  (R*V+R+V)*fitScalarBudget s T ρ p₀

theorem nativeFittingSizeAny {R V : ℕ} (s n T : ℕ) [NeZero s] (ρ p₀ : ℚ) (hn : 0 < n)
    (x : Fin s) (ys : Estimation.Steps (Fin s) (executableCover n T).1)
    (rows : Row (Fin s) ≃ Fin R) (cols : Var (Fin s) ≃ Fin V) :
    totalBits (fitTape ρ p₀ (uniformEmpirical x _ ys) rows cols) ≤ fittingTapeBudget s T ρ p₀ := by
  have re : R=3*s^2+2*s+4 := by
    have h := Fintype.card_congr rows
    simp [Row,Fintype.card_sum,Fintype.card_prod] at h
    rw [←h]; ring
  have ce : V=s^2+s+2 := by
    have h := Fintype.card_congr cols
    simp [Var,Fintype.card_sum,Fintype.card_prod] at h
    rw [←h]; ring
  subst R V
  exact nativeFittingInputSize s n T ρ p₀ hn x ys rows cols

end RestlessMatchings.NativeSolver
