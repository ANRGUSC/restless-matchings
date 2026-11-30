import Statements.BinaryDivision
import Statements.PriceDecoder

namespace RestlessMatchings.CorrectedPricing
open Planning.BPMRuntime

abbrev PricePair (w : ℕ) := Word w × Word w

def prefixNumbers {w : ℕ} (p : PricePair w) := (p.1.value,p.2.value)

/-- Append the next Euclidean quotient to every convergent of the tail. -/
def rebuildPrefixes {w : ℕ} (q : Word w) : List (PricePair w) → List (PricePair w) × ℕ
  | [] => ([],1)
  | (s,t)::xs =>
    let (prod,c₁) := q.times s
    let (num,c₂) := prod.plus t
    let (tail,rest) := rebuildPrefixes q xs
    ((num,s)::tail,rest+c₁+c₂+4)

def wordPrefixes {w : ℕ} (one : Word w) : ℕ → Word w → Word w → List (PricePair w) × ℕ
  | 0,_,_ => ([],1)
  | fuel+1,a,b =>
    let (q,r,divCost) := Word.divModWord b a
    let (endOfFraction,testCost) := r.isZero
    if endOfFraction then ([(q,one)],divCost+testCost+3)
    else
      let (next,nextCost) := wordPrefixes one fuel b r
      let (lifted,liftCost) := rebuildPrefixes q next
      ((q,one)::lifted,divCost+testCost+nextCost+liftCost+4)

def prefixStageCost (w fuel : ℕ) :=
  2*w+2+w*(23*w+7) + (3*w+1) + 6 + fuel*(2*w+1+w*(20*w+4)+(10*w+1)+4)

def BinaryPricePrefixes : Prop :=
  ∀ (w : ℕ) (one a b : Word w), one.value = 1 → 0 < b.value →
    2*b.value ≤ 2^w →
    let fuel := 2*w+1
    let out := wordPrefixes one fuel a b
    out.1.map prefixNumbers = pricePrefixes a.value b.value ∧
    out.2 ≤ 1+fuel*prefixStageCost w fuel

end RestlessMatchings.CorrectedPricing
