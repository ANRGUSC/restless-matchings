import Statements.RedrawRuntimeRows
import Statements.RedrawRuntimeKernel

namespace RestlessMatchings.RedrawRuntime.Binary
open scoped BigOperators

/-- Binary parameters returned for a fitted edge. Positivity of the
denominators and equality to the fitted LP vector use only known inputs. -/
structure FitWords {s : ℕ} {ρ p₀ : ℚ} (fit : RedrawFit.Fit (Fin s) ρ p₀) where
  persistence : Fraction
  weights : Fin s → Fraction
  persistence_eq : persistence.ratio = fit.persistence
  weights_eq : ∀ j, (weights j).ratio = fit.weights j
  persistence_pos : 0 < value persistence.denominator
  weights_pos : ∀ j, 0 < value (weights j).denominator

def preparedMatrix {s : ℕ} (states : Word) (counts : Fin s → Fin s → Word) (i j : Fin s) : ℚ :=
  let row := prepareRow states (List.ofFn (counts i))
  (value (row.numerator (counts i j)):ℚ)/value row.denominator

def tableAt {s : ℕ} {ρ p₀ : ℚ} {fit : RedrawFit.Fit (Fin s) ρ p₀}
    (encoding : FitWords fit) (D : ℕ) (i j : Fin s) :=
  fittedTable encoding.persistence (encoding.weights j) (decide (i=j)) D

/-- Sum the charged work of writing one shared denominator per origin
row and one predicted trajectory per ordered state pair on each edge. -/
def graphTableCost {E : Type} [Fintype E] {s : E → ℕ} {ρ p₀ : ℚ}
    (states : E → Word) (counts : (e : E) → Fin (s e) → Fin (s e) → Word)
    {fits : (e : E) → RedrawFit.Fit (Fin (s e)) ρ p₀}
    (enc : ∀ e, FitWords (fits e)) (D : ℕ) : ℕ :=
  ∑ e, ∑ i, ((prepareRow (states e) (List.ofFn (counts e i))).cost +
    ∑ j, (tableAt (enc e) D i j).cost)

def rowBudget (s w : ℕ) := 3+s*(w+s+3)+(w+s)

def tableBudget (w D : ℕ) :=
  let B := 3*w
  5+3*w*(3*w+3)+D*(8+(3*B+2)*(1+(2*B+1)*D+2*B+3))

/-- The graph sum counts all origin and destination rows, including edges
with heterogeneous state cardinalities. In particular a table is built
once at each ordered state pair independently of the planning iterates. -/
def GraphPreprocessing : Prop :=
  ∀ (E : Type) [Fintype E] (s : E → ℕ) [∀ e,NeZero (s e)]
    (ρ p₀ : ℚ) (q D S w wFit : ℕ) (initial : ∀ e, Fin (s e))
    (history : ∀ e, Estimation.Steps (Fin (s e)) q)
    (states : E → Word) (counts : (e : E) → Fin (s e) → Fin (s e) → Word)
    (fits : ∀ e, RedrawFit.Fit (Fin (s e)) ρ p₀) (enc : ∀ e, FitWords (fits e)),
    (∀ e, s e ≤ S) → (∀ e, value (states e) = s e) →
    (∀ e i j, value (counts e i j) = RedrawFit.count i j (initial e) q (history e) ∧
      (counts e i j).length ≤ w) →
    (∀ e, (enc e).persistence.numerator.length ≤ wFit ∧ (enc e).persistence.denominator.length ≤ wFit ∧
      ∀ j, ((enc e).weights j).numerator.length ≤ wFit ∧ ((enc e).weights j).denominator.length ≤ wFit) →
    (∀ e, preparedMatrix (states e) (counts e) = RedrawRegret.uniformEmpirical (initial e) q (history e)) ∧
    (∀ e i j, let t := tableAt (enc e) D i j
      ((t.current::t.previous).map (fun x => (x.ratio : ℝ))) =
        (List.range (D+1)).reverse.map (fun d =>
          Estimation.probability (Prediction.predict (fits e).law (Prediction.Law.point i) d) (·=j))) ∧
    graphTableCost states counts enc D ≤ (Fintype.card E)*S*(rowBudget S w+S*tableBudget wFit D)

end RestlessMatchings.RedrawRuntime.Binary
