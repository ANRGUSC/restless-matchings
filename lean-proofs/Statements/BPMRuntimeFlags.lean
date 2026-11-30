import Statements.BPMRuntimeExtraction

namespace RestlessMatchings.Planning.BPMRuntime

/-- A positive retained weight is detected by testing for nonzero on
its nonnegative numerator. The high bit of the signed drift determines
whether the state is good. Both tests use the same width as extraction. -/
def stateFlags {w} (zero localV excess : EncodedFraction w) (half : Word w)
    (states : List (WordTerm w)) : Bool × Bool × ℕ :=
  let (drift,c₁) := wordDrift zero localV states
  let (neg,c₂) := drift.num.atLeast half
  let (noEdge,c₃) := excess.num.isZero
  (!noEdge,neg,c₁+c₂+c₃+2)

def SlotFlagCost : Prop :=
  ∀ (s d b : ℕ) (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c q : ℚ)
    (v : Fin (s+1) → ℚ) (i : Fin (s+1)), 0 ≤ q →
    (Fraction.ofRat c).Fits b → (Fraction.ofRat q).Fits b → (Fraction.ofRat (m.reward i)).Fits b →
    (∀ j, (Fraction.ofRat (m.weight i j)).Fits b) → (∀ j, (Fraction.ofRat (v j)).Fits b) →
    (∀ t, (Fraction.ofRat (m.switch i t)).Fits b ∧ m.age t ≤ 2^b) →
    let w := (s+1)*(3*b+2)+5*b+4
    ∀ (zero localV excess : EncodedFraction w) (half : Word w) (states : Fin (s+1) → WordTerm w),
      zero.Encodes (Fraction.ofNat 0) → localV.Encodes (Fraction.ofRat (v i)) →
      excess.Encodes (Fraction.ofRat q) → half.value=2^(w-1) →
      (∀ j, (states j).weight.Encodes (Fraction.ofRat (m.weight i j)) ∧
        (states j).potential.Encodes (Fraction.ofRat (v j))) →
      let out := stateFlags zero localV excess half (List.ofFn states)
      out.1 = decide (0<q) ∧ out.2.1 = decide (edgeDrift m v i < 0) ∧
        out.2.2 ≤ 5+(s+1)*(10*wordPrimitiveBudget w+1)+2*wordPrimitiveBudget w

end RestlessMatchings.Planning.BPMRuntime
