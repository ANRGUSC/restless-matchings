import Statements.RedrawRuntimeGraph
import Statements.RedrawRuntimePolicy
import Statements.CoverSearch
import Mathlib.Data.Nat.Size

namespace RestlessMatchings.RedrawRuntime
open MainRegret Prediction Planning Estimation RedrawFit RedrawRegret Binary
open scoped BigOperators

/-- Canonical binary words for the magnitude of a fitted rational.
Persistence and redraw weights are nonnegative. -/
def rationalWords (x : ℚ) : Fraction := ⟨x.num.natAbs.bits,x.den.bits⟩

def rationalWidth (x : ℚ) : ℕ := max x.num.natAbs.size x.den.size

def outputWidth {E : Type} [Fintype E] {s : E → ℕ} {ρ p₀ : ℚ}
    (fit : (e : E) → Fit (Fin (s e)) ρ p₀) : ℕ :=
  Finset.univ.sup fun e => max (rationalWidth (fit e).persistence)
    (Finset.univ.sup fun j => rationalWidth ((fit e).weights j))

/-- Input correspondence for the exploration counters. Fitting starts
from the tabulated counts, which uniquely determine these binary words. -/
def observedCounts {E : Type} {s : E → ℕ} {q : ℕ} (hist : Data (fun e => Fin (s e)) q)
    (e : E) (i j : Fin (s e)) : Word := (count i j (hist e).1 q (hist e).2).bits

/-- Algorithm entry point after observing counts. Both the fitter and the
price/schedule routine are supplied before observing a channel or prior. -/
def fitFromCounts {m n : ℕ} {s : Edge m n → ℕ} [∀ e, NeZero (s e)] {ρ p₀ : ℚ}
    {r : (e : Edge m n) → Fin (s e) → ℝ} {hr : ∀ e, UnitTest (r e)} {c T : ℕ}
    (routines : LearnerRoutines (fun e => Fin (s e)) ρ p₀ r hr c T)
    (counts : (e : Edge m n) → Fin (s e) → Fin (s e) → Word) (e : Edge m n) :=
  routines.fitAt e (preparedMatrix (s e).bits (counts e))

def constructionCost {E : Type} [Fintype E] {s : E → ℕ} {ρ p₀ : ℚ}
    (counts : (e : E) → Fin (s e) → Fin (s e) → Word)
    (fit : (e : E) → Fit (Fin (s e)) ρ p₀) (c : ℕ) : ℕ :=
  ∑ e, ∑ i, ((prepareRow (s e).bits (List.ofFn (counts e i))).cost + ∑ j,
    (fittedTable (rationalWords (fit e).persistence) (rationalWords ((fit e).weights j)) (decide (i=j)) c).cost)

/-- Same learner for the computational and reward conclusions. The only
policy routines supplied are the certified fitter and priced scheduler.
The graph-wide cost covers the work from observed counts to empirical rows
and from the solver's actual rational output to truncated kernel tables. -/
def CountToPolicyExecution : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n) (S : ℕ) (p₀ ρ : ℚ),
    0 < S → 0 < p₀ → 0 ≤ ρ → ρ < 1 →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (s : Edge m n → ℕ) [∀ e, NeZero (s e)],
      (∀ e, s e ≤ S) →
      ∀ (r : (e : Edge m n) → Fin (s e) → ℝ) (hr : ∀ e, UnitTest (r e)) (T : ℕ), 0 < T →
      let q := (executableCover n T).1
      let c := (executableCutoff ρ.num.natAbs ρ.den T).1
      ∀ routines : LearnerRoutines (fun e => Fin (s e)) ρ p₀ r hr c T,
      let fit := fun (hist : Data (fun e => Fin (s e)) q) => fitFromCounts routines (observedCounts hist)
      (∀ (P : Kernel (fun e => Fin (s e))) (θ : Edge m n → ℝ) (w : (e : Edge m n) → Fin (s e) → ℝ),
        (∀ e, Regular ρ p₀ (θ e) (w e)) →
        (∀ e i j, probability (P e i) (· = j) = entry (θ e) (w e) i j) →
        ∀ (prior : (e : Edge m n) → Law (Fin (s e)))
          (v : Horizon.Optimum (CCM.horizonModel (informationModel (design prior r) P))),
        v.value T (fun _ => .unseen 0)/3 - correctedReward hmn P prior r hr T q c fit
          (fun hist => routines.schedule (fit hist)) ≤ C₀*correctedGrowth T) ∧
      (∀ hist, constructionCost (observedCounts hist) (fit hist) c ≤
        Fintype.card (Edge m n)*S * (rowBudget S (1+Nat.clog 2 (2*T)) +
          S*tableBudget (outputWidth (fit hist)) c))

end RestlessMatchings.RedrawRuntime
