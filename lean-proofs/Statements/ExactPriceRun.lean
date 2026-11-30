import Statements.PriceDecoder
import Statements.RationalPriceRun

namespace RestlessMatchings.CorrectedPricing
open scoped BigOperators

/-- Run the pricing iteration once and decode every vertex. The limit
price is absent from the algorithm's inputs. -/
def exactPriceVector {n e : ℕ} (M : Fin n → Fin e → ℚ) (oracle : Fin e → ℚ → ℚ)
    (Δ J : ℕ) : Option (Vector (Option ℚ) n) :=
  (priceRun M oracle Δ (4*J^2)).map (fun x =>
    x.map (fun q => decodePrice q.num.toNat q.den J))

/-- With an exact rational edge evaluator, the implemented algorithm
returns each coordinate of a balanced price using its denominator bound. -/
def ExactPriceRun : Prop :=
  ∀ (n e Δ J : ℕ) (M : Fin n → Fin e → ℚ) (oracle : Fin e → ℚ → ℚ)
    (F : Fin e → ℝ → ℝ) (p : Fin n → ℚ), 0 < n → 0 < J →
    (∀ i j, 0 ≤ M i j) → (∀ i, ∑ j, M i j ≤ Δ) →
    (∀ j, ∑ i, M i j = 2) →
    (∀ j c, 0 ≤ c → 0 ≤ F j c ∧ F j c ≤ 1) →
    (∀ j a b, 0 ≤ a → a ≤ b → 0 ≤ F j a-F j b ∧ F j a-F j b ≤ b-a) →
    (∀ j q, (oracle j q : ℝ) = F j q) →
    (∀ i, 0 ≤ p i) → (∀ i, (p i).den ≤ J) →
    (∀ i, (p i:ℝ) = localBudget (fun v j => (M v j:ℝ)) F (fun v => (p v:ℝ)) i) →
    exactPriceVector M oracle Δ J = some (Vector.ofFn (fun i => some (p i)))

/-- Distance from each returned dyadic coordinate to the exact balanced price. -/
def PriceDistanceAtStop : Prop :=
  ∀ (n e Δ J : ℕ) (M : Fin n → Fin e → ℚ) (oracle : Fin e → ℚ → ℚ)
    (F : Fin e → ℝ → ℝ) (p : Fin n → ℚ), 0 < n → 0 < J →
    (∀ i j, 0 ≤ M i j) → (∀ i, ∑ j, M i j ≤ Δ) →
    (∀ j, ∑ i, M i j = 2) →
    (∀ j c, 0 ≤ c → 0 ≤ F j c ∧ F j c ≤ 1) →
    (∀ j a b, 0 ≤ a → a ≤ b → 0 ≤ F j a-F j b ∧ F j a-F j b ≤ b-a) →
    (∀ j q, (oracle j q : ℝ) = F j q) →
    (∀ i, 0 ≤ p i) → (∀ i, (p i).den ≤ J) →
    (∀ i, (p i:ℝ) = localBudget (fun v j => (M v j:ℝ)) F (fun v => (p v:ℝ)) i) →
    ∃ x, priceRun M oracle Δ (4*J^2) = some x ∧
      ∀ i : Fin n, |x[i]-p i| ≤ 1/(4*(J:ℚ)^2)

end RestlessMatchings.CorrectedPricing
