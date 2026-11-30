import Statements.CorrectedPricing
import Mathlib.Data.Nat.Size

namespace RestlessMatchings.CorrectedPricing

/-- Numerator/denominator pairs of the finite convergents of a nonnegative rational.
The Euclidean quotients rebuild each prefix without rational normalization. -/
def pricePrefixes (a b : ℕ) : List (ℕ × ℕ) :=
  if _h : 0 < b ∧ 0 < a % b then
    (a / b, 1) :: (pricePrefixes b (a % b)).map
      (fun (s,t) => (a / b * s + t, s))
  else [(a / b, 1)]
termination_by b
decreasing_by exact Nat.mod_lt _ _h.1

def prefixValue (v : ℕ × ℕ) : ℚ := (v.1 : ℚ) / v.2

/-- Decode a rounded price using only its integer numerator and denominator and
the input-derived denominator bound. The acceptance test uses exact rationals. -/
def decodePrice (a b J : ℕ) : Option ℚ :=
  ((pricePrefixes a b).map prefixValue).find? (fun q =>
    decide (q.den ≤ J ∧ |(a:ℚ)/b-q| ≤ 1/(4*(J:ℚ)^2)))

def PriceDecoderCorrect : Prop :=
  ∀ (a b J : ℕ), 0 < b →
    (pricePrefixes a b).length ≤ 2*b.size+1 ∧
    (∀ v ∈ pricePrefixes a b, v.1 ≤ a ∧ 0 < v.2 ∧ v.2 ≤ b) ∧
    ∀ p : ℚ, p.den ≤ J → |(a:ℚ)/b-p| ≤ 1/(4*(J:ℚ)^2) →
      decodePrice a b J = some p

end RestlessMatchings.CorrectedPricing
