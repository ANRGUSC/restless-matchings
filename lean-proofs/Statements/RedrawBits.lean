import Mathlib.Data.Rat.Cast.Order

namespace RestlessMatchings.RedrawBits

/-- Nonnegative rational input or coefficient with an explicit binary-size
bound on a numerator and positive denominator representing its value. -/
def Fits (x : ℚ) (bits : ℕ) : Prop :=
  ∃ a b : ℕ, 0<b ∧ a≤2^bits ∧ b≤2^bits ∧ x=(a:ℚ)/b

/-- Absolute sizes of the actual rational local LP coefficients for redraw.
Rows at integer age d have factor f=1−θ^d and switching weights π; the
diagonal coefficient has magnitude f(1−π) and the others have fπ. -/
def LocalCoefficientBits : Prop :=
  ∀ (θ ω price r : ℚ) (t w p b d : ℕ), Fits θ t → 0 ≤ θ → θ < 1 →
    Fits ω w → ω ≤ 1-θ → Fits price p → Fits r b →
    let π := ω/(1-θ)
    let f := 1-θ^d
    Fits π (w+t) ∧ Fits f (t*d) ∧ Fits (f*π) (t*d+(w+t)) ∧
    Fits (f*(1-π)) (t*d+(w+t)) ∧ Fits |price-r| (p+b)

end RestlessMatchings.RedrawBits
