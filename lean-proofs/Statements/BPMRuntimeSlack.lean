import Statements.BPMRuntimeBinary

namespace RestlessMatchings.Planning.BPMRuntime

structure EncodedFraction (w : ℕ) where
  num : Word w
  den : Word w

namespace EncodedFraction

def Encodes {w : ℕ} (a : EncodedFraction w) (x : Fraction) : Prop :=
  (2^w:ℤ) ∣ (a.num.value:ℤ) - x.numerator ∧
  (2^w:ℤ) ∣ (a.den.value:ℤ) - x.denominator

def product {w : ℕ} (a b : EncodedFraction w) : EncodedFraction w × ℕ :=
  let (n,c₁) := a.num.times b.num
  let (d,c₂) := a.den.times b.den
  (⟨n,d⟩,c₁+c₂)

def combine {w : ℕ} (subtract : Bool) (a b : EncodedFraction w) : EncodedFraction w × ℕ :=
  let (lhs,c₁) := a.num.times b.den
  let (rhs,c₂) := b.num.times a.den
  let (n,c₃) := if subtract then lhs.minus rhs else lhs.plus rhs
  let (d,c₄) := a.den.times b.den
  (⟨n,d⟩,c₁+c₂+c₃+c₄)

end EncodedFraction

structure WordTerm (w : ℕ) where
  weight : EncodedFraction w
  potential : EncodedFraction w

/-- The same dot product as the rational evaluator, on Boolean cells. -/
def wordDrift {w : ℕ} (zero localPotential : EncodedFraction w) :
    List (WordTerm w) → EncodedFraction w × ℕ
  | [] => (zero,1)
  | t :: ts =>
    let (diff,c₁) := t.potential.combine true localPotential
    let (term,c₂) := t.weight.product diff
    let (tail,c₃) := wordDrift zero localPotential ts
    let (out,c₄) := term.combine false tail
    (out,c₁+c₂+c₃+c₄+1)

structure WordEndpoint (w : ℕ) where
  age : EncodedFraction w
  factor : EncodedFraction w

def wordTight {w : ℕ} (price excess reward drift : EncodedFraction w)
    (edge : WordEndpoint w) : Bool × ℕ :=
  let (time,c₁) := edge.age.product excess
  let (sum,c₂) := price.combine false time
  let (delta,c₃) := sum.combine true reward
  let (switch,c₄) := edge.factor.product drift
  let (slack,c₅) := delta.combine true switch
  let (tight,c₆) := slack.num.isZero
  (tight,c₁+c₂+c₃+c₄+c₅+c₆)

def wordSweep {w : ℕ} (c excess reward drift : EncodedFraction w) :
    List (WordEndpoint w) → List Bool × ℕ
  | [] => ([],1)
  | t::ts =>
    let (flag,here) := wordTight c excess reward drift t
    let (flags,rest) := wordSweep c excess reward drift ts
    (flag::flags, here+rest+2)

def wordPrimitiveBudget (w : ℕ) := 2*w+1+w*(20*w+4)+13*w+2

/-- Check all tight endpoints of one state with fixed-width binary
arithmetic and a polynomial total charge in width and table dimensions.
The input words encode the actual rational LP output and table. -/
def BitCostedThresholdTests : Prop :=
  ∀ (s d b : ℕ) (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c q : ℚ)
    (v : Fin (s+1) → ℚ) (i : Fin (s+1)),
    (Fraction.ofRat c).Fits b → (Fraction.ofRat q).Fits b →
    (Fraction.ofRat (m.reward i)).Fits b →
    (∀ j, (Fraction.ofRat (m.weight i j)).Fits b) →
    (∀ j, (Fraction.ofRat (v j)).Fits b) →
    (∀ t, (Fraction.ofRat (m.switch i t)).Fits b ∧ m.age t ≤ 2^b) →
    let w := (s+1)*(3*b+2)+5*b+4
    ∀ (z localV C Q R : EncodedFraction w) (rows : Fin (s+1) → WordTerm w)
      (endpoints : Fin d → WordEndpoint w),
      z.Encodes (Fraction.ofNat 0) → localV.Encodes (Fraction.ofRat (v i)) →
      C.Encodes (Fraction.ofRat c) → Q.Encodes (Fraction.ofRat q) →
      R.Encodes (Fraction.ofRat (m.reward i)) →
      (∀ j, (rows j).weight.Encodes (Fraction.ofRat (m.weight i j)) ∧
        (rows j).potential.Encodes (Fraction.ofRat (v j))) →
      (∀ t, (endpoints t).age.Encodes (Fraction.ofNat (m.age t)) ∧
        (endpoints t).factor.Encodes (Fraction.ofRat (m.switch i t))) →
      let drift := wordDrift z localV (List.ofFn rows)
      let flags := wordSweep C Q R drift.1 (List.ofFn endpoints)
      flags.1 = List.ofFn (fun t => decide
        ((integerSlack m c q i (integerDrift m v i) t).numerator = 0)) ∧
      drift.2 + flags.2 ≤ 2+(s+1)*(10*wordPrimitiveBudget w+1)+
        d*(17*wordPrimitiveBudget w+2)

end RestlessMatchings.Planning.BPMRuntime
