import Statements.CorrectedRedraw
import Mathlib.Data.Nat.Log

namespace RestlessMatchings.RedrawRuntime

/-- Compare successive unreduced integer products. The fuel is a termination
cap. The loop returns as soon as the tail test succeeds. The second output
counts the integer comparisons actually made. -/
def cutoffLoop (a b : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (0, 0)
  | fuel + 1, u, v =>
    if u ≤ v then (1, 1) else
      let rest := cutoffLoop a b fuel (u*a) (v*b)
      (rest.1+1, rest.2+1)

/-- Start at age one with the known persistence upper bound a/b. Comparing
T*a^d and b^d avoids reduction or division in the loop. -/
def executableCutoff (a b T : ℕ) : ℕ × ℕ :=
  cutoffLoop a b (1+b*T) (T*a) b

/-- The actual cutoff and comparison count coincide with the least positive
cutoff used by the corrected learner. The operands inspected at every
visited age admit polynomial bit budgets. The last bounds also cover the
right-hand sides calculated from the learner's observed counts. -/
def CutoffAndEmpiricalEncoding : Prop :=
  (∀ a b T : ℕ, a < b → 0 < T →
    let ρ := (a:ℝ) / b
    let D := (executableCutoff a b T).1
    1 ≤ D ∧ executableCutoff a b T = (D,D) ∧
    ρ^D ≤ 1/(T:ℝ) ∧ (∀ d : ℕ, 1 ≤ d → ρ^d ≤ 1/(T:ℝ) → D ≤ d) ∧
    (D:ℝ) ≤ 1 + (1-ρ)⁻¹ * Real.log T ∧
    ∀ d ≤ D, T*a^d ≤ 2^(Nat.clog 2 T + D*Nat.clog 2 b) ∧
      b^d ≤ 2^(D*Nat.clog 2 b)) ∧
  (∀ (S : Type) [Fintype S] [Nonempty S] [DecidableEq S]
    (x : S) (q : ℕ) (ys : Estimation.Steps S q) (i j : S),
    ∃ u v : ℕ, 0 < v ∧ u ≤ v ∧ v ≤ max q (Fintype.card S) ∧
      RedrawRegret.uniformEmpirical x q ys i j = (u:ℚ)/v)

end RestlessMatchings.RedrawRuntime
