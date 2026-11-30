import Statements.GraphPrecisionInit

namespace RestlessMatchings.Planning.BPMRuntime
open BPM CorrectedPricing Matrix

/-- The initialized graph run produces the same prices as the graph planner
whose policy satisfies the factor-three reward bound. -/
def InitializedGraphPrice : Prop :=
  ∀ (n e : ℕ) (s d : Fin e → ℕ) (K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j)))
    (ch : Channels (Fin e) (fun j => Fin (s j+1))) (data : ∀ j, RationalEndpoints (K j))
    (M : Matrix (Fin n) (Fin e) ℤ) (solve : ∀ j c, 0 ≤ c → PriceAnswer (data j).model c),
    Represents K ch → (∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) → (∀ j, ∑ i, M i j = 2) →
    ∀ tape : List Bool, let h := tape.length
      n ≤ h → e ≤ h → (∀ j, s j ≤ h ∧ d j ≤ h) →
      (∀ j i, (Fraction.ofRat ((data j).model.reward i)).Fits h) →
      (∀ j i k, (Fraction.ofRat ((data j).model.weight i k)).Fits h) →
      (∀ j i t, (Fraction.ofRat ((data j).model.switch i t)).Fits h) →
      (∀ j t, (data j).model.age t ≤ 2^h) →
      let (j,u,cost) := precisionInit tape
      let J := RedrawRuntime.Binary.value j
      (if n=0 then some (Vector.replicate n (some 0)) else
        exactPriceVector (M.map (Int.cast : ℤ → ℚ)) (priceAnswerValue solve) e J) =
        graphExactPriceVector M (fun x => (data x).model) solve ∧
      RedrawRuntime.Binary.value u = 4*J^2 ∧ cost ≤ 100*((h+4)^9+1)

end RestlessMatchings.Planning.BPMRuntime
