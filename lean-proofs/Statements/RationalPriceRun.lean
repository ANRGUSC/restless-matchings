import Statements.DyadicPrices
import Mathlib.Data.Nat.Size

namespace RestlessMatchings.CorrectedPricing
open scoped BigOperators

/-- Evaluate each edge once at its endpoint price. Store the values before
summing incident edges, since graph vertices share edge LP results. -/
def priceBudgets {n e : ℕ} (M : Fin n → Fin e → ℚ) (oracle : Fin e → ℚ → ℚ)
    (p : Vector ℚ n) : Vector ℚ n :=
  let w := Vector.ofFn (fun j => oracle j (∑ i, M i j*p[i]))
  Vector.ofFn (fun i => ∑ j, M i j*w[j])

def priceRound {n : ℕ} (L den : ℕ) (p b : Vector ℚ n) : Vector ℚ n :=
  Vector.ofFn (fun i =>
    let z := max (p[i] - (p[i]-b[i])/L) 0
    (⌊z*den⌋₊ : ℚ)/den)

/-- Stop at the first acceptable residual. Each iteration materializes both
vectors before the recursive call; a final unsuccessful test returns none. -/
def runPriceLoop {n e : ℕ} (M : Fin n → Fin e → ℚ) (oracle : Fin e → ℚ → ℚ)
    (L den u : ℕ) : ℕ → Vector ℚ n → Option (Vector ℚ n)
  | 0,p =>
    let b := priceBudgets M oracle p
    if (∑ i : Fin n, |p[i]-b[i]|) ≤ 1/(u:ℚ) then some p else none
  | k+1,p =>
    let b := priceBudgets M oracle p
    if (∑ i : Fin n, |p[i]-b[i]|) ≤ 1/(u:ℚ) then some p
    else runPriceLoop M oracle L den u k (priceRound L den p b)

def priceRun {n e : ℕ} (M : Fin n → Fin e → ℚ) (oracle : Fin e → ℚ → ℚ)
    (Δ u : ℕ) : Option (Vector ℚ n) :=
  let L := 1+2*Δ
  let den := 2^(Nat.clog 2 (2*L^2*n*u))
  let fuel := 1+L*(2*L*n*Δ*u+1).size
  runPriceLoop M oracle L den u fuel (Vector.replicate n 0)

/-- At reciprocal integer precision, the rational program terminates
successfully with the residual used by both paper planners. Its proof
uses the semantic contract of its edge LP subroutine. -/
def RationalPriceRun : Prop :=
  ∀ (n e Δ u : ℕ) (M : Fin n → Fin e → ℚ) (oracle : Fin e → ℚ → ℚ)
    (F : Fin e → ℝ → ℝ), 0 < n → 0 < u →
    (∀ i j, 0 ≤ M i j) → (∀ i, ∑ j, M i j ≤ Δ) →
    (∀ j, ∑ i, M i j = 2) →
    (∀ j c, 0 ≤ c → 0 ≤ F j c ∧ F j c ≤ 1) →
    (∀ j a b, 0 ≤ a → a ≤ b → 0 ≤ F j a-F j b ∧ F j a-F j b ≤ b-a) →
    (∀ j q, (oracle j q : ℝ) = F j q) →
    ∃ p, priceRun M oracle Δ u = some p ∧
      (∑ i : Fin n, |p[i]-(priceBudgets M oracle p)[i]|) ≤ 1/(u:ℚ)

end RestlessMatchings.CorrectedPricing
