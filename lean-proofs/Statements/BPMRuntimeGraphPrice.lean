import Statements.BPMRuntimeOutput
import Statements.ExactPriceRun
import Statements.RepresentedPriceRecovery

namespace RestlessMatchings.Planning.BPMRuntime
open BPM CorrectedPricing Matrix
open scoped BigOperators

structure RationalEndpoints {s d : ℕ} (K : ThresholdData (Fin (s+1)) (Fin d)) where
  model : LocalLP.Input (Fin (s+1)) (Fin d)
  age : K.age = model.age
  rewards : ∀ i, K.reward i = (model.reward i : ℝ)
  factors : ∀ i t, K.factor i (K.age t) = (model.switch i t : ℝ)
  weights : ∀ i j, K.weight i j = (model.weight i j : ℝ)

/-- Primal and dual outputs of the actual finite edge price LP. -/
structure PriceAnswer {s d : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c : ℚ) where
  x : Option (Fin (s+1)) → ℚ
  y : Option (Fin (s+1) × Fin d) → ℚ
  correct : CostedLP.OptimalOutput (CostedLP.priceMatrix m c) (CostedLP.priceRhs m c)
    (CostedLP.minimize none) x y

def transitionEntry {s d : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d))
    (i : Fin (s+1)) (t : Fin d) (j : Fin (s+1)) : ℚ :=
  if i = j then 1 - m.switch i t * ∑ k, if i=k then 0 else m.weight i k
  else m.switch i t * m.weight i j

def priceAnswerValue {e : ℕ} {s d : Fin e → ℕ}
    {m : ∀ j, LocalLP.Input (Fin (s j+1)) (Fin (d j))}
    (solve : ∀ j c, 0 ≤ c → PriceAnswer (m j) c) (j : Fin e) (q : ℚ) : ℚ :=
  (solve j (max q 0) (le_max_right _ _)).x none

/-- Obtain the precision bound and all edge evaluations from the represented
source LP tables. The dimension-zero graph returns the empty price vector. -/
def graphExactPriceVector {n e : ℕ} {s d : Fin e → ℕ}
    (M : Matrix (Fin n) (Fin e) ℤ) (m : ∀ j, LocalLP.Input (Fin (s j+1)) (Fin (d j)))
    (solve : ∀ j c, 0 ≤ c → PriceAnswer (m j) c) : Option (Vector (Option ℚ) n) :=
  if n=0 then some (Vector.replicate n (some 0)) else
    let J := representedPriceBound n e (fun j => (m j).age) (fun j => transitionEntry (m j))
      (fun j => (m j).reward)
    exactPriceVector (M.map (Int.cast : ℤ → ℚ)) (priceAnswerValue solve) e J

/-- Exact pricing has no supplied real value function, balanced vector,
occupation basis, or precision certificate. Its sole algorithmic parameter
is a solver for the actual rational edge LPs at nonnegative prices. -/
def GraphPriceFromLPs : Prop :=
  ∀ (n e : ℕ) (s d : Fin e → ℕ)
    (K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j))) (ch : Channels (Fin e) (fun j => Fin (s j+1)))
    (data : ∀ j, RationalEndpoints (K j)) (M : Matrix (Fin n) (Fin e) ℤ)
    (solve : ∀ j c, 0 ≤ c → PriceAnswer (data j).model c), Represents K ch →
    (∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) → (∀ j, ∑ i, M i j = 2) →
    ∃ p : Fin n → ℚ, graphExactPriceVector M (fun j => (data j).model) solve =
      some (Vector.ofFn fun i => some (p i)) ∧ (∀ i, 0 ≤ p i) ∧
      ∀ i, p i = ∑ j, (M i j:ℚ) * priceAnswerValue solve j (∑ v, (M v j:ℚ)*p v)

/-- Exact pricing works with any computable upper bound on the coordinate denominators. -/
def GraphPriceWithBound : Prop :=
  ∀ (n e : ℕ) (s d : Fin e → ℕ)
    (K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j))) (ch : Channels (Fin e) (fun j => Fin (s j+1)))
    (data : ∀ j, RationalEndpoints (K j)) (M : Matrix (Fin n) (Fin e) ℤ)
    (solve : ∀ j c, 0 ≤ c → PriceAnswer (data j).model c), Represents K ch →
    (∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) → (∀ j, ∑ i, M i j = 2) →
    ∀ J : ℕ, representedPriceBound n e (fun j => (data j).model.age)
      (fun j => transitionEntry (data j).model) (fun j => (data j).model.reward) ≤ J →
    ∃ p : Fin n → ℚ, (if n=0 then some (Vector.replicate n (some 0)) else
      exactPriceVector (M.map (Int.cast : ℤ → ℚ)) (priceAnswerValue solve) e J) =
      some (Vector.ofFn fun i => some (p i)) ∧ graphExactPriceVector M (fun j => (data j).model) solve =
      some (Vector.ofFn fun i => some (p i)) ∧ (∀ i, 0 ≤ p i) ∧
      ∀ i, p i = ∑ j, (M i j:ℚ) * priceAnswerValue solve j (∑ v, (M v j:ℚ)*p v)

end RestlessMatchings.Planning.BPMRuntime
