import Statements.RedrawRuntimePrice
import Statements.BPMRuntimeExtraction
import Statements.BPMRuntimeMatrix
import Statements.RedrawRuntimeFitTape

namespace RestlessMatchings.RedrawRuntime
open Planning BPMRuntime RedrawFit

def rawPower (x : Fraction) : ℕ → Fraction
  | 0 => .ofNat 1
  | d+1 => (rawPower x d).mul x

def wordPower {w : ℕ} (one x : EncodedFraction w) : ℕ → EncodedFraction w × ℕ
  | 0 => (one,1)
  | d+1 =>
    let prev := wordPower one x d
    let next := prev.1.product x
    (next.1,prev.2+next.2+1)

def rawSwitch (x : Fraction) (d : ℕ) := (Fraction.ofNat 1).sub (rawPower x d)

/-- Reciprocal of a strictly positive unreduced fraction. -/
def rawInverse (x : Fraction) : Fraction := ⟨(x.denominator:ℤ),x.numerator.natAbs⟩

def rawWeight (x a : Fraction) := a.mul (rawInverse ((Fraction.ofNat 1).sub x))

structure ModelFieldWords (w : ℕ) where
  switch : EncodedFraction w
  weight : EncodedFraction w
  cost : ℕ

/-- Form both fields of the fitted local model. Swapping the numerator
and denominator implements the reciprocal since 1−θ is positive. -/
def modelFieldWords {w : ℕ} (one theta weight : EncodedFraction w) (d : ℕ) : ModelFieldWords w :=
  let p := wordPower one theta d
  let sw := one.combine true p.1
  let gap := one.combine true theta
  let mass := weight.product ⟨gap.1.den,gap.1.num⟩
  ⟨sw.1,mass.1,p.2+sw.2+gap.2+mass.2+3⟩

def modelFieldWidth (b D : ℕ) := (D+2)*b + D + 2

/-- From the fitted LP's rational coordinates to the actual nonstationary
switch and stationary mass read by the graph planner. The bound holds
for each possible planning age and for raw and canonical rationals. -/
def FittedModelEncoding : Prop :=
  ∀ (s D b : ℕ) [NeZero s] (ρ p₀ : ℚ) (fit : Fit (Fin s) ρ p₀), ρ < 1 →
    ∀ (r : Fin s → ℚ) (i j : Fin s) (d : Fin D),
    scalarDigits fit.persistence ≤ b → scalarDigits (fit.weights j) ≤ b →
    let theta := Fraction.ofRat fit.persistence
    let weight := Fraction.ofRat (fit.weights j)
    let a := d.val+1
    let B := modelFieldWidth b D
    let w := B+2
    let words := modelFieldWords (encodeFraction w (.ofNat 1)) (encodeFraction w theta)
      (encodeFraction w weight) a
    let sw := rawSwitch theta a
    let mass := rawWeight theta weight
    let m := fittedPriceInput fit r D
    words.switch.Encodes sw ∧ words.weight.Encodes mass ∧
    sw.value = m.switch i d ∧ mass.value = m.weight i j ∧ sw.Fits B ∧ mass.Fits B ∧
    (Fraction.ofRat (m.switch i d)).Fits B ∧ (Fraction.ofRat (m.weight i j)).Fits B ∧
    m.age d ≤ 2^B ∧ words.cost ≤ 4+D*(2*wordPrimitiveBudget w+1)+10*wordPrimitiveBudget w

end RestlessMatchings.RedrawRuntime
