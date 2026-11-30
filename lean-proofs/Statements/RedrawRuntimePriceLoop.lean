import Statements.RedrawRuntimeDegree
import Statements.BPMRuntimeLoop

namespace RestlessMatchings.RedrawRuntime
open Planning.BPMRuntime CorrectedPricing

/-- The source coordinates determine all initial words. The extra width
b accommodates the returned local LP values. -/
def priceBaseWidth (m n T : ℕ) :=
  let L := 1+2*n
  2+2*L.size+(m+n).size+n.size+Nat.clog 2 (2*T)

def learnerPriceWidth (m n T b : ℕ) :=
  b+n.size+(1+2*n).size+priceBaseWidth m n T

def learnerGrid (m n T : ℕ) := 2^(Nat.clog 2 (2*(1+2*n)^2*(m+n)*T))

def learnerPriceWords {m n : ℕ} (T B : ℕ)
    (solve : Fin (m*n) → PricePair ((m*n+4)*(B+1)+2) → PricePair ((m*n+4)*(B+1)+2) × ℕ) :=
  let w := (m*n+4)*(B+1)+2
  let W := (m+n+3)*(3*w+1)+3
  let z := Word.zero w
  let o := Word.ofNat w 1
  let L := 1+2*n
  let grid := Word.ofNat w (learnerGrid m n T)
  let pass := bipartiteSharedPass z o (Word.ofNat w L) grid
    (Word.zero W) (Word.ofNat W 1) (Word.ofNat W (2^w)) (Word.ofNat W T)
    (leftIndex m n) (rightIndex m n) (observedMask m n) solve
  timedPriceLoop pass (1+L*(2*L*(m+n)*n*T+1).size) (Vector.replicate (m+n) z)

/-- Execute the same Δ=n pricing iteration as the statistical regret
theorem and bound its complete graph passes given the word-level LP routine. -/
def LearnerPriceLoop : Prop :=
  ∀ m n T b K : ℕ, m ≤ n → 0 < T →
    let B := learnerPriceWidth m n T b
    let w := (m*n+4)*(B+1)+2
    let W := (m+n+3)*(3*w+1)+3
    let den := learnerGrid m n T
    let grid := Word.ofNat w den
    ∀ (solve : Fin (m*n) → PricePair w → PricePair w × ℕ) (scalar : Fin (m*n) → ℚ → ℚ),
    WordSolverSpec B (n*den) K grid solve scalar →
    let out := learnerPriceWords T B solve
    out.1.map (vertexPrices grid) = priceRun (RedrawRuntime.graphIncidence m n) scalar n T ∧
      out.2 ≤ (2+(1+2*n)*priceBaseWidth m n T)*(bipartitePassBudget (m+n) (m*n) w W K+2)

end RestlessMatchings.RedrawRuntime
