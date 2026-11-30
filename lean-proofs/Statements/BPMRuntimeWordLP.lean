import Statements.BPMRuntimeLoop

namespace RestlessMatchings.Planning.BPMRuntime
open CorrectedPricing

def positivePair {w} (q : ℚ) : PricePair w :=
  (Word.ofNat w q.num.natAbs,Word.ofNat w q.den)

/-- Read the excess-price coordinate of the very same primal vector used
by the graph planner; the surrounding caller supplies its charged work. -/
def edgeAnswerWords {e w : ℕ} {s d : Fin e → ℕ}
    {m : ∀ j, LocalLP.Input (Fin (s j+1)) (Fin (d j))}
    (solve : ∀ j c, 0 ≤ c → PriceAnswer (m j) c)
    (charge : Fin e → PricePair w → ℕ) (j : Fin e) (arg : PricePair w) :
    PricePair w × ℕ :=
  (positivePair (priceAnswerValue solve j (prefixValue (prefixNumbers arg))),charge j arg)

end RestlessMatchings.Planning.BPMRuntime
