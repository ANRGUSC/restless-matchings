import Statements.BPMRuntimeThresholds

namespace RestlessMatchings.Planning.BPMRuntime

/-- An unreduced signed fraction. The input and the operations below have
positive denominators, so evaluating a row requires no division or gcd. -/
structure Fraction where
  numerator : ℤ
  denominator : ℕ
deriving Repr

namespace Fraction

def ofRat (q : ℚ) : Fraction := ⟨q.num,q.den⟩
def ofNat (n : ℕ) : Fraction := ⟨n,1⟩
def value (x : Fraction) : ℚ := x.numerator / (x.denominator : ℚ)

def add (x y : Fraction) : Fraction :=
  ⟨x.numerator * y.denominator + y.numerator * x.denominator, x.denominator * y.denominator⟩

def sub (x y : Fraction) : Fraction :=
  ⟨x.numerator * y.denominator - y.numerator * x.denominator, x.denominator * y.denominator⟩

def mul (x y : Fraction) : Fraction :=
  ⟨x.numerator * y.numerator, x.denominator * y.denominator⟩

def Fits (x : Fraction) (bits : ℕ) : Prop :=
  0 < x.denominator ∧ x.numerator.natAbs ≤ 2^bits ∧ x.denominator ≤ 2^bits

end Fraction

/-- 'sum' and 'maximum magnitude exponent' for the actual partial
fractions (including the empty sum) of the dot product. -/
def accumulate : List Fraction → Fraction
  | [] => Fraction.ofNat 0
  | x :: xs => x.add (accumulate xs)

def rowTerm {s d : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d))
    (v : Fin (s+1) → ℚ) (i j : Fin (s+1)) : Fraction :=
  (Fraction.ofRat (m.weight i j)).mul ((Fraction.ofRat (v j)).sub (Fraction.ofRat (v i)))

def integerDrift {s d : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d))
    (v : Fin (s+1) → ℚ) (i : Fin (s+1)) : Fraction :=
  accumulate (List.ofFn (rowTerm m v i))

def integerSlack {s d : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d))
    (c w : ℚ) (i : Fin (s+1)) (drift : Fraction) (t : Fin d) : Fraction :=
  ((((Fraction.ofRat c).add ((Fraction.ofNat (m.age t)).mul (Fraction.ofRat w))).sub
    (Fraction.ofRat (m.reward i))).sub ((Fraction.ofRat (m.switch i t)).mul drift))

def integerThreshold {s d : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d))
    (c w : ℚ) (i : Fin (s+1)) (drift : Fraction) : Option ℕ × ℕ :=
  scanThresholds m.age (fun t => decide ((integerSlack m c w i drift t).numerator = 0))
    (List.finRange d)

/-- Uniform bound on every dot-product suffix, and each resulting slack.
The unreduced integer tests give exactly the same least threshold as the
rational evaluator. The exponents are polynomial even when denominator
products are numerically exponential. -/
def IntegerThresholdRows : Prop :=
  ∀ (s d b : ℕ) (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c w : ℚ)
    (v : Fin (s+1) → ℚ) (i : Fin (s+1)),
    (Fraction.ofRat c).Fits b → (Fraction.ofRat w).Fits b →
    (Fraction.ofRat (m.reward i)).Fits b →
    (∀ j, (Fraction.ofRat (m.weight i j)).Fits b) →
    (∀ j, (Fraction.ofRat (v j)).Fits b) →
    (∀ t, (Fraction.ofRat (m.switch i t)).Fits b ∧ m.age t ≤ 2^b) →
    let drift := integerDrift m v i
    let B := (s+1)*(3*b+2)
    (∀ k, (accumulate ((List.ofFn (rowTerm m v i)).drop k)).Fits B) ∧
    drift.value = edgeDrift m v i ∧
    (∀ t, (integerSlack m c w i drift t).Fits (B+5*b+3)) ∧
    integerThreshold m c w i drift = thresholdFromDrift m c w (edgeDrift m v i) i

end RestlessMatchings.Planning.BPMRuntime
