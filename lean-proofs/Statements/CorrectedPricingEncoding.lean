import Statements.CorrectedPricing
import Mathlib.Data.Rat.Lemmas

namespace RestlessMatchings.CorrectedPricing
open scoped BigOperators

/-- D is one basis determinant magnitude per edge. Given the denominator
divisibilities from Cramer's rule, all active affine functions have a
single common denominator. The last assertion bounds the binary exponent
of the exact-price denominator J using only input bounds. -/
def ActiveCellEncoding : Prop :=
  ∀ (e n Δ d A R : ℕ) (D : Fin e → ℕ) (I : Fin e → Type) [∀ j, Fintype (I j)]
    (r x : (j : Fin e) → I j → ℚ),
    (∀ j, D j ≤ (d*A)^d) →
    (∀ j i, (r j i).den ∣ R) → (∀ j i, (x j i).den ∣ D j) →
    let Z := R * ∏ j, D j
    (∀ j, (∑ i, x j i).den ∣ Z ∧ (∑ i, r j i*x j i).den ∣ Z) ∧
    ∀ vertexBits degreeBits dimBits entryBits rewardBits : ℕ,
      n ≤ 2^vertexBits → 1+Δ ≤ 2^degreeBits → d ≤ 2^dimBits →
      A ≤ 2^entryBits → R ≤ 2^rewardBits →
      (n*(Z*(1+Δ)))^n ≤ 2^(n*(vertexBits+degreeBits+rewardBits+e*d*(dimBits+entryBits)))

end RestlessMatchings.CorrectedPricing
