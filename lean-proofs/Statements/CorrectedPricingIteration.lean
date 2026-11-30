import Statements.CorrectedPricing
import Statements.DyadicPrices

namespace RestlessMatchings.CorrectedPricing
open scoped BigOperators
noncomputable section

/-- Apply the binary grid price iteration to a rationally represented
balanced price vector of bounded denominator. One iteration count works
for every coordinate, using only the known upper bound J. -/
def RoundedExactPriceRecovery : Prop :=
  ∀ (n J : ℕ) (E : Type) [Fintype E] (M : Fin n → E → ℝ) (F : E → ℝ → ℝ)
    (Δ : ℝ) (p : Fin n → ℚ), 0 < n → 0 < J → 0 ≤ Δ →
    (∀ v e, 0 ≤ M v e) → (∀ v, ∑ e, M v e ≤ Δ) → (∀ e, ∑ v, M v e = 2) →
    (∀ e c, 0 ≤ c → 0 ≤ F e c ∧ F e c ≤ 1) →
    (∀ e a b, 0 ≤ a → a ≤ b → 0 ≤ F e a-F e b ∧ F e a-F e b ≤ b-a) →
    (∀ i, 0 ≤ (p i:ℝ)) → (∀ i, (p i).den ≤ J) →
    (∀ i, (p i:ℝ) = localBudget M F (fun j => (p j:ℝ)) i) →
    let ξ := 1/(4*(J:ℝ)^2)
    let L := 1+2*Δ
    let den := 2^(priceBits L n ξ)
    let seq := roundedPrices M F L den
    ∃ k : ℕ, (k:ℝ) ≤ 1+L*Real.log (⌈2*L*n*Δ/ξ⌉₊+1:ℕ) ∧
      ∀ i, (∃ a : ℕ, (a:ℝ) ≤ Δ*den ∧ seq k i = a/(den:ℝ)) ∧
        |seq k i-(p i:ℝ)| ≤ ξ ∧ (∃ j, p i = (seq k i).convergent j) ∧
        ∀ q : ℚ, q.den ≤ J → |seq k i-q| ≤ ξ → q = p i

end
end RestlessMatchings.CorrectedPricing
