import Statements.RepresentedPriceRecovery
import Mathlib.Data.Nat.Size

namespace RestlessMatchings.CorrectedPricing
open LocalPlanner
open scoped BigOperators
noncomputable section

/-- A bit budget for an uncleared LP row, including its right-hand side.
It accounts for every input denominator and for the largest input numerator. -/
def occupationRowBits {S D : Type} [Fintype S] [Fintype D] [DecidableEq S]
    (age : D → ℕ) (P : S → D → S → ℚ) (i : Option S) : ℕ :=
  let row := occupationMatrix age P i
  (occupationRhs i).den.size + (∑ k, (row k).den.size) +
    Finset.univ.sup (fun k => (row k).num.natAbs.size)

/-- Binary precision for exact prices in terms of the original rational LP
rows and reward encodings, before any denominator clearing or determinants. -/
def PricePrecision : Prop :=
  ∀ (e n Δ : ℕ) (S D : Fin e → Type)
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Fintype (D j)]
    (age : ∀ j, D j → ℕ) (P : ∀ j, S j → D j → S j → ℚ) (r : ∀ j, S j → ℚ),
    let d := max 1 (Finset.univ.sup (fun j => Fintype.card (S j)+1))
    let rowBits := Finset.univ.sup (fun j => Finset.univ.sup (occupationRowBits (age j) (P j)))
    let rewardBits := ∑ j, ∑ i, (r j i).den.size
    let bits := n * (n.size + rewardBits + e*d*(d.size + rowBits) + (1+Δ).size)
    let J := representedPriceBound n Δ age P r
    J ≤ 2^bits ∧ 4*J^2 ≤ 2^(2*bits+2)

end
end RestlessMatchings.CorrectedPricing
