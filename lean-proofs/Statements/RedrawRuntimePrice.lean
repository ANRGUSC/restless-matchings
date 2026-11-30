import Statements.RedrawRuntimeGraph
import Statements.LocalPriceLP

namespace RestlessMatchings.RedrawRuntime
open RedrawFit Binary Planning

/-- The rational price-LP data for the fitted edge at ages 1 through D. -/
def fittedPriceInput {s : ℕ} {ρ p₀ : ℚ} (fit : Fit (Fin s) ρ p₀)
    (reward : Fin s → ℚ) (D : ℕ) : LocalLP.Input (Fin s) (Fin D) where
  age d := d.val+1
  reward := reward
  switch _ d := 1-fit.persistence^(d.val+1)
  weight _ j := fit.weights j/(1-fit.persistence)

/-- The signed potential coefficient in the actual local LP is the
computed transition-cell probability minus its identity entry. This
holds for every candidate age, even at zero persistence or a tied price. -/
def KernelToPriceLP : Prop :=
  ∀ (s D : ℕ) [NeZero s] (ρ p₀ : ℚ) (fit : Fit (Fin s) ρ p₀),
    ρ < 1 → ∀ (enc : FitWords fit) (reward : Fin s → ℚ) (price : ℚ)
      (i j : Fin s) (d : Fin D),
    let row := LocalLP.row (fittedPriceInput fit reward D) price (some (i,d))
    let cell := (tableAt enc (d.val+1) i j).current.ratio
    row.1 = -(d.val+1:ℚ) ∧ row.2.1 j = cell - (if i=j then 1 else 0) ∧
      row.2.2 = price-reward i

end RestlessMatchings.RedrawRuntime
