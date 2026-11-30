import Statements.RedrawRuntimeSchedule
import Statements.RationalPriceRun
import Mathlib.Logic.Equiv.Fin.Basic

namespace RestlessMatchings.RedrawRuntime
open MainRegret Prediction Planning BPM RedrawFit RedrawRegret CorrectedPricing
open scoped BigOperators

def vertexNumber (m n : ℕ) : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
def edgeNumber (m n : ℕ) : Edge m n ≃ Fin (m*n) := finProdFinEquiv

def graphIncidence (m n : ℕ) (v : Fin (m+n)) (z : Fin (m*n)) : ℚ :=
  let e := (edgeNumber m n).symm z
  Sum.elim (fun i => if e.1=i then 1 else 0) (fun j => if e.2=j then 1 else 0)
    ((vertexNumber m n).symm v)

structure EdgeOptimum {s D : ℕ} (model : LocalLP.Input (Fin (s+1)) (Fin D)) (cost : ℚ) where
  point : Option (Fin (s+1)) → ℚ
  multiplier : Option (Fin (s+1) × Fin D) → ℚ
  correct : CostedLP.OptimalOutput (CostedLP.priceMatrix model cost) (CostedLP.priceRhs model cost)
    (CostedLP.minimize none) point multiplier

/-- Calls to the rational optimizer are the only algorithm parameters
supplied for pricing. Negative arguments are clipped to zero; successful
rounded prices and all the final LP queries are nonnegative. -/
def fittedEdgeOracle {m n : ℕ} {s : Edge m n → ℕ} {ρ p₀ : ℚ}
    {fit : (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀} {r : (e : Edge m n) → Fin (s e+1) → ℚ}
    {D : ℕ}
    (solve : (e : Edge m n) → (p : ℚ) → 0 ≤ p → EdgeOptimum (fittedPriceInput (fit e) (r e) D) p)
    (j : Fin (m*n)) (q : ℚ) :=
  (solve ((edgeNumber m n).symm j) (max q 0) (le_max_right _ _)).point none

/-- The actual rational iteration succeeds on these concrete LPs. Its
prices supply the final certified LP vectors and satisfy total residual
1/T on the graph, without assuming a scheduler or a price certificate. -/
def FittedGraphPricing : Prop :=
  ∀ m n [NeZero m] [NeZero n] (hmn : m ≤ n) (s : Edge m n → ℕ) (ρ p₀ : ℚ)
    (fit : (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀) (r : (e : Edge m n) → Fin (s e+1) → ℚ),
    (∀ e, UnitTest (fun i => (r e i:ℝ))) → ρ < 1 → 0 < p₀ →
    ∀ D T : ℕ, 0 < D → 0 < T →
    ∀ solve : (e : Edge m n) → (p : ℚ) → 0 ≤ p → EdgeOptimum (fittedPriceInput (fit e) (r e) D) p,
    ∃ p : Vector ℚ (m+n), priceRun (graphIncidence m n) (fittedEdgeOracle solve) n T = some p ∧
    ∃ out : FinalPriceOutputs s fit r D (T:ℝ)⁻¹,
      (∀ i, out.left i = p[vertexNumber m n (.inl i)]) ∧
      (∀ j, out.right j = p[vertexNumber m n (.inr j)]) ∧
      (∀ e, out.primal e = (solve e (out.left e.1+out.right e.2)
        (add_nonneg (out.left_nonneg _) (out.right_nonneg _))).point)

end RestlessMatchings.RedrawRuntime
