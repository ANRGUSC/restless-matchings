import Statements.RedrawRuntimeBits

namespace RestlessMatchings.RedrawRuntime.Binary

structure Fraction where
  numerator : Word
  denominator : Word

def Fraction.ratio (x : Fraction) : ℚ := (value x.numerator : ℚ)/value x.denominator

/-- For common denominator c and parameters θ=a/c, ωⱼ=b/c, a transition
probability updates by p ↦ θp+ωⱼ. Unreduced binary fractions suffice. -/
def kernelStep (a b c : Word) (x : Fraction) : Fraction × ℕ :=
  let ax := mul a x.numerator
  let by' := mul b x.denominator
  let cy := mul c x.denominator
  let sum := add ax.1 by'.1 false
  (⟨sum.1,cy.1⟩,ax.2+by'.2+cy.2+sum.2+1)

structure KernelTable where
  current : Fraction
  previous : List Fraction
  cost : ℕ

/-- Emit probabilities for every age from zero to the cutoff. The current
entry and its predecessors are stored newest first. -/
def kernelTable (a b c : Word) (diagonal : Bool) : ℕ → KernelTable
  | 0 => ⟨⟨[diagonal],[true]⟩,[],1⟩
  | d+1 =>
    let t := kernelTable a b c diagonal d
    let next := kernelStep a b c t.current
    ⟨next.1,t.current::t.previous,t.cost+next.2+1⟩

/-- Build common-denominator constants from separate fitted rational
coordinates, once per destination cell. -/
def fittedTable (θ ω : Fraction) (diagonal : Bool) (d : ℕ) : KernelTable :=
  let a := mul θ.numerator ω.denominator
  let b := mul θ.denominator ω.numerator
  let c := mul θ.denominator ω.denominator
  let t := kernelTable a.1 b.1 c.1 diagonal d
  {t with cost := a.2+b.2+c.2+t.cost+1}

/-- The computed integer fractions equal the statistical learner's actual
predictive probabilities at all ages. The bound is polynomial in the
fitted input word width and the cutoff. -/
def FittedKernelRuntime : Prop :=
  ∀ (S : Type) [Fintype S] [Nonempty S] [DecidableEq S] {ρ p₀ : ℚ}
    (fit : RedrawFit.Fit S ρ p₀) (i j : S) (θ ω : Fraction) (w D : ℕ),
    θ.ratio = fit.persistence → ω.ratio = fit.weights j →
    0 < value θ.denominator → 0 < value ω.denominator →
    θ.numerator.length ≤ w → θ.denominator.length ≤ w →
    ω.numerator.length ≤ w → ω.denominator.length ≤ w →
    let t := fittedTable θ ω (decide (i=j)) D
    let B := 3*w
    ((t.current::t.previous).map (fun x => (x.ratio : ℝ))) =
      (List.range (D+1)).reverse.map (fun d =>
        Estimation.probability (Prediction.predict fit.law (Prediction.Law.point i) d) (·=j)) ∧
    t.cost ≤ 5 + 3*w*(3*w+3) + D*(8+(3*B+2)*(1+(2*B+1)*D+2*B+3))

end RestlessMatchings.RedrawRuntime.Binary
