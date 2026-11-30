import Statements.CorrectedRedraw
import Mathlib.Data.Nat.Log

namespace RestlessMatchings.RedrawRegret

/-- Search the positive integer candidates in (lo, lo + 2^k]. Each
nonterminal step evaluates exactly one midpoint and follows just one half.
The result records the answer and the number of calls to the test. -/
def binaryCoverSearch (test : ℕ → Bool) : ℕ → ℕ → ℕ × ℕ
  | 0, lo => (lo+1,0)
  | k+1, lo =>
    let mid := lo+2^k
    let result := binaryCoverSearch test k (if test mid then lo else mid)
    (result.1,result.2+1)

/-- Executable cover selection on binary natural numbers. Compute the
target, squared matching width, and search depth once before bisection. -/
def executableCover (n T : ℕ) : ℕ × ℕ :=
  let k := Nat.clog 2 (2*T)
  let target := T^2*k
  let widthSquared := n^2
  binaryCoverSearch (fun mid => decide (target ≤ widthSquared*mid^3)) k 0

/-- Exact agreement with the corrected paper's least positive block.
The search uses exactly ceil(log2(2T)) cubic comparisons, and its bracket
and both integer operands admit the indicated bit-size bounds. -/
def CoverSearchCorrect : Prop :=
  ∀ n T : ℕ, 0 < n →
    let k := Nat.clog 2 (2*T)
    let b := Nat.clog 2 n
    executableCover n T = (cubicCover n T,k) ∧
    0 < (executableCover n T).1 ∧ (executableCover n T).1 ≤ 2^k ∧
    T^2*coverLog T ≤ 2^(3*k) ∧
    ∀ x : ℕ, x ≤ 2^k → n^2*x^3 ≤ 2^(2*b+3*k)

end RestlessMatchings.RedrawRegret
