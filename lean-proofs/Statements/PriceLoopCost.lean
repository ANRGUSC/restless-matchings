import Statements.RationalPriceRun

namespace RestlessMatchings.CorrectedPricing
open scoped BigOperators

/-- One pass computes the stopping decision and the next configuration, retaining
the same precision at each pass. The final pass only returns a current state
when its test is true. The overhead counts the branch and the loop control. -/
def timedPriceLoop {S : Type} (pass : S → Bool × S × ℕ) : ℕ → S → Option S × ℕ
  | 0,s =>
    let (ok,_,cost) := pass s
    (if ok then some s else none,cost+2)
  | k+1,s =>
    let (ok,t,cost) := pass s
    if ok then (some s,cost+2) else
      let (out,rest) := timedPriceLoop pass k t
      (out,cost+rest+2)

/-- A finite binary implementation of an entire graph pass can be substituted
in the rational stopping loop. Only reachable configurations need a cost
bound. The number of passes is polynomial in the binary precision of u. -/
def PriceLoopCost : Prop :=
  ∀ (n e Δ u U : ℕ), u ≤ 2^U →
    let L := 1+2*Δ
    let d := Nat.clog 2 (2*L^2*n*u)
    let den := 2^d
    let fuel := 1+L*(2*L*n*Δ*u+1).size
    let width := 2+2*L.size+n.size+Δ.size+U
    d ≤ width ∧ Δ*den ≤ 2^(Δ.size+width) ∧ fuel+1 ≤ 2+L*width ∧
    ∀ (S : Type) (repr : S → Vector ℚ n) (valid : S → Prop)
      (pass : S → Bool × S × ℕ) (K : ℕ) (M : Fin n → Fin e → ℚ)
      (oracle : Fin e → ℚ → ℚ),
      (∀ s, valid s →
        let b := priceBudgets M oracle (repr s)
        (pass s).1 = decide ((∑ i : Fin n, |(repr s)[i]-b[i]|) ≤ 1/(u:ℚ)) ∧
        repr (pass s).2.1 = priceRound L den (repr s) b ∧
        valid (pass s).2.1 ∧ (pass s).2.2 ≤ K) →
      ∀ s, valid s → repr s = Vector.replicate n 0 →
        let out := timedPriceLoop pass fuel s
        out.1.map repr = priceRun M oracle Δ u ∧ out.2 ≤ (2+L*width)*(K+2)

end RestlessMatchings.CorrectedPricing
