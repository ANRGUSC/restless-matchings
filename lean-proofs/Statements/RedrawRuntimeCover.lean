import Statements.RedrawRuntimeBits
import Statements.CoverSearch
import Mathlib.Data.Nat.Size

namespace RestlessMatchings.RedrawRuntime.Binary

/-- A single high bit after k low zero bits. -/
def powerWord : ℕ → Word
  | 0 => [true]
  | k+1 => false :: powerWord k

/-- Encode a small index by bit additions; only indices bounded by the
horizon word length are encoded in this way. -/
def encodeIndex : ℕ → Word × ℕ
  | 0 => ([],1)
  | k+1 =>
    let prev := encodeIndex k
    let next := add prev.1 [true] false
    (next.1,prev.2+next.2+1)

/-- From the canonical positive horizon word, compute ceil(log₂(2T)).
The equality test distinguishes powers of two at the short-width boundary. -/
def depth (t : Word) : ℕ × ℕ :=
  let l := t.length
  let test := leDigits t (powerWord (l-1)) true
  (if test.1 then l else l+1,l+(l-1)+test.2+2)

def cubicTest (nSquared target mid : Word) : Bool × ℕ :=
  let squared := mul mid mid
  let cubed := mul mid squared.1
  let rhs := mul nSquared cubed.1
  let cmp := leDigits target rhs.1 true
  (cmp.1,squared.2+cubed.2+rhs.2+cmp.2+1)

def bisect (nSquared target : Word) : ℕ → Word → Word × ℕ
  | 0,lo => add lo [true] false
  | k+1,lo =>
    let mid := add lo (powerWord k) false
    let test := cubicTest nSquared target mid.1
    let next := bisect nSquared target k (if test.1 then lo else mid.1)
    (next.1,k+1+mid.2+test.2+next.2+1)

/-- The search materializes the constant square and target before its
first query, then branches exactly once per midpoint. -/
def coverWords (n t : Word) : Word × ℕ :=
  let k := depth t
  let logBits := encodeIndex k.1
  let n2 := mul n n
  let t2 := mul t t
  let target := mul logBits.1 t2.1
  let res := bisect n2.1 target.1 k.1 []
  (res.1,k.2+logBits.2+n2.2+t2.2+target.2+res.2+1)

/-- The loop, both powers, additions, comparisons and depth calculation
are all charged in binary digit/list operations. -/
def ExplorationDigitRuntime : Prop :=
  ∀ (n T : ℕ), 0 < n → 0 < T →
    let res := coverWords n.bits T.bits
    let w := 10*(n.size+T.size+2)
    value res.1 = RedrawRegret.cubicCover n T ∧
      res.2 ≤ 200*(w+1)^3

end RestlessMatchings.RedrawRuntime.Binary
