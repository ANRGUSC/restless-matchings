import Statements.BPMRuntimeReward
import Statements.CostedLPBridge
import Mathlib.Data.Nat.Log

namespace RestlessMatchings.Planning.BPMRuntime
open scoped BigOperators

def rationalWidth (q : ℚ) := Nat.clog 2 q.num.natAbs + Nat.clog 2 q.den

/-- A width determined by the binary sizes of the input table, its price
and the solver's actual output vector. Each table entry occurs once. -/
def outputWidth {s d : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c : ℚ)
    (x : Option (Fin (s+1)) → ℚ) : ℕ :=
  rationalWidth c + (∑ j, rationalWidth (x j)) + (∑ i, rationalWidth (m.reward i)) +
    (∑ i, ∑ j, rationalWidth (m.weight i j)) + (∑ i, ∑ t, rationalWidth (m.switch i t)) +
    ∑ t, Nat.clog 2 (m.age t)

/-- The field values subsequently executed by the scheduler are the
primal coordinates returned by a single rational primal-dual solve.
The encoding budget is computed directly from these same fields. -/
def SolverCreatesEdge : Prop :=
  ∀ (s d : ℕ) (K : ThresholdData (Fin (s+1)) (Fin d))
    (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c : ℚ)
    (x : Option (Fin (s+1)) → ℚ) (y : Option (Fin (s+1) × Fin d) → ℚ),
    K.age = m.age → (∀ i, K.reward i = (m.reward i : ℝ)) →
    (∀ i t, K.factor i (K.age t) = (m.switch i t : ℝ)) →
    (∀ i j, K.weight i j = (m.weight i j : ℝ)) →
    CostedLP.OptimalOutput (CostedLP.priceMatrix m c) (CostedLP.priceRhs m c)
      (CostedLP.minimize none) x y →
    ∃ result : SolvedEdge K, result.model = m ∧ result.c = c ∧ result.excess = x none ∧
      result.potential = (fun j => x (some j)) ∧ result.bits = outputWidth m c x

end RestlessMatchings.Planning.BPMRuntime
