import Statements.MainRegret

namespace RestlessMatchings.MainRegret.Sharp
open Prediction Planning Estimation BiasPerturbation
noncomputable section

def StrongRegret : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Edge m n → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] (D T q : ℕ), (∀ e, Fintype.card (S e) ≤ D) →
    ∀ (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
      (fit : Data S q → Kernel S) (p₀ ρ δ : ℝ), 0 < p₀ → 0 ≤ ρ → ρ < 1 → 0 < δ → δ < 1 →
      (∀ e x a, p₀ ≤ probability (P e x) (· = a)) →
      (∀ ω e x y, TVLe (fit ω e x) (fit ω e y) ρ) → (∀ e, UnitTest (r e)) →
      (∀ ω b, RowsWithin (rawRows q ω) (rowProb P) b →
        RowsWithin (rawRows q ω) (rowProb (fit ω)) b) →
      n*(q+1) ≤ T →
      let X := Real.log (4 * (Fintype.card (Edge m n) : ℝ) * D / δ)
      let Y := Real.log (2 * (Fintype.card (Edge m n) : ℝ) * D / δ)
      16 * p₀⁻¹ * X ≤ q →
      let Λ := (1-ρ)⁻¹
      let B := (Fintype.card (Edge m n) : ℝ) * Λ
      let β := 4 * Real.sqrt ((D+Y)/(p₀*q))
      let p := informationModel (design prior r) P
      let f := fun ω => informationModel (design prior r) (fit ω)
      ∀ (sp : Solution p) (sq : (ω : Data S q) → Solution (f ω))
        (v : Horizon.Optimum (CCM.horizonModel p)),
        LabelOscillation sp.bias Λ → SpanAtMost sp.bias B →
        (∀ ω, LabelOscillation (sq ω).bias Λ) → (∀ ω, SpanAtMost (sq ω).bias B) →
        v.value T (fun _ => .unseen 0) -
          (explorationLaw hmn q P prior).mean (fun ω => explorationReward r q ω +
            blockReward p (sq ω).select (T-n*(q+1)) (afterCover hmn q ω)) ≤
        m*n*(q+1:ℕ) + 2*(m:ℝ)*(Λ+Λ^2)*T*β + 2*B + δ*m*T

/-- Optimized CCM on a feasible horizon: choose δ=1/T and round the
continuous exploration optimum upward, subject to the estimation cutoff. -/
def OptimizedStrongRegret : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Edge m n → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] (D T : ℕ), (∀ e, Fintype.card (S e) ≤ D) → 1 < T →
    ∀ (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
      (p₀ ρ : ℝ), 0 < p₀ → 0 ≤ ρ → ρ < 1 → (∀ e, UnitTest (r e)) →
      (∀ e x a, p₀ ≤ probability (P e x) (· = a)) →
      let Λ := (1-ρ)⁻¹
      let B := (Fintype.card (Edge m n) : ℝ) * Λ
      let δ := (T : ℝ)⁻¹
      let X := Real.log (4*(Fintype.card (Edge m n) : ℝ)*D/δ)
      let Y := Real.log (2*(Fintype.card (Edge m n) : ℝ)*D/δ)
      let a := (m : ℝ)*n
      let b := 8*m*(Λ+Λ^2)*Real.sqrt ((D+Y)/p₀)
      let qmin := ⌈16*p₀⁻¹*X⌉₊
      let q := explorationChoice a b T qmin
      n*(q+1) ≤ T →
      ∀ fit : Data S q → Kernel S,
      (∀ ω e x y, TVLe (fit ω e x) (fit ω e y) ρ) →
      (∀ ω d, RowsWithin (rawRows q ω) (rowProb P) d →
        RowsWithin (rawRows q ω) (rowProb (fit ω)) d) →
      let p := informationModel (design prior r) P
      let f := fun ω => informationModel (design prior r) (fit ω)
      ∀ (sp : Solution p) (sq : (ω : Data S q) → Solution (f ω))
        (v : Horizon.Optimum (CCM.horizonModel p)),
        LabelOscillation sp.bias Λ → SpanAtMost sp.bias B →
        (∀ ω, LabelOscillation (sq ω).bias Λ) → (∀ ω, SpanAtMost (sq ω).bias B) →
        v.value T (fun _ => .unseen 0) -
          (explorationLaw hmn q P prior).mean (fun ω => explorationReward r q ω +
            blockReward p (sq ω).select (T-n*(q+1)) (afterCover hmn q ω)) ≤
        2*(a*b^2)^(1/3 : ℝ)*(T : ℝ)^(2/3 : ℝ)+a*(qmin+2)+2*B+m

/-- Both the fixed-budget and optimized-budget conclusions of the strong
regret theorem, conditional on the preceding ACOE and span lemma. -/
def StrongRegretBounds : Prop := StrongRegret ∧ OptimizedStrongRegret

end

/-- Finite-horizon CCM regret with existence of a maximizing stationary fitted selector
and a finite-horizon oracle, constructed from the component kernels. -/
def OracleStrongRegret : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Edge m n → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] (D T q : ℕ), (∀ e, Fintype.card (S e) ≤ D) →
    ∀ (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
      (fit : Data S q → Kernel S) (p₀ ρ δ : ℝ), 0 < p₀ → 0 ≤ ρ → ρ < 1 → 0 < δ → δ < 1 →
      (∀ e x y, TVLe (P e x) (P e y) ρ) →
      (∀ e x a, p₀ ≤ probability (P e x) (· = a)) →
      (∀ ω e x y, TVLe (fit ω e x) (fit ω e y) ρ) → (∀ e, UnitTest (r e)) →
      (∀ ω b, RowsWithin (rawRows q ω) (rowProb P) b →
        RowsWithin (rawRows q ω) (rowProb (fit ω)) b) →
      n*(q+1) ≤ T →
      let X := Real.log (4 * (Fintype.card (Edge m n) : ℝ) * D / δ)
      let Y := Real.log (2 * (Fintype.card (Edge m n) : ℝ) * D / δ)
      16 * p₀⁻¹ * X ≤ q →
      let Λ := (1-ρ)⁻¹
      let B := (Fintype.card (Edge m n) : ℝ) * Λ
      let β := 4 * Real.sqrt ((D+Y)/(p₀*q))
      let p := informationModel (design prior r) P
      let f := fun ω => informationModel (design prior r) (fit ω)
      ∃ (sq : (ω : Data S q) → Solution (f ω))
        (v : Horizon.Optimum (CCM.horizonModel p)),
        (∀ ω, LabelOscillation (sq ω).bias Λ) ∧ (∀ ω, SpanAtMost (sq ω).bias B) ∧
        v.value T (fun _ => .unseen 0) -
          (explorationLaw hmn q P prior).mean (fun ω => explorationReward r q ω +
            blockReward p (sq ω).select (T-n*(q+1)) (afterCover hmn q ω)) ≤
        m*n*(q+1:ℕ) + 2*(m:ℝ)*(Λ+Λ^2)*T*β + 2*B + δ*m*T

/-- Optimized CCM on a feasible horizon: choose δ=1/T and round the
continuous exploration optimum upward, subject to the estimation cutoff. -/
def OptimizedOracleStrongRegret : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Edge m n → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] (D T : ℕ), (∀ e, Fintype.card (S e) ≤ D) → 1 < T →
    ∀ (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
      (p₀ ρ : ℝ), 0 < p₀ → 0 ≤ ρ → ρ < 1 → (∀ e, UnitTest (r e)) →
      (∀ e x y, TVLe (P e x) (P e y) ρ) →
      (∀ e x a, p₀ ≤ probability (P e x) (· = a)) →
      let Λ := (1-ρ)⁻¹
      let B := (Fintype.card (Edge m n) : ℝ) * Λ
      let δ := (T : ℝ)⁻¹
      let X := Real.log (4*(Fintype.card (Edge m n) : ℝ)*D/δ)
      let Y := Real.log (2*(Fintype.card (Edge m n) : ℝ)*D/δ)
      let a := (m : ℝ)*n
      let b := 8*m*(Λ+Λ^2)*Real.sqrt ((D+Y)/p₀)
      let qmin := ⌈16*p₀⁻¹*X⌉₊
      let q := explorationChoice a b T qmin
      n*(q+1) ≤ T →
      ∀ fit : Data S q → Kernel S,
      (∀ ω e x y, TVLe (fit ω e x) (fit ω e y) ρ) →
      (∀ ω d, RowsWithin (rawRows q ω) (rowProb P) d →
        RowsWithin (rawRows q ω) (rowProb (fit ω)) d) →
      let p := informationModel (design prior r) P
      let f := fun ω => informationModel (design prior r) (fit ω)
      ∃ (sq : (ω : Data S q) → Solution (f ω))
        (v : Horizon.Optimum (CCM.horizonModel p)),
        (∀ ω, LabelOscillation (sq ω).bias Λ) ∧ (∀ ω, SpanAtMost (sq ω).bias B) ∧
        v.value T (fun _ => .unseen 0) -
          (explorationLaw hmn q P prior).mean (fun ω => explorationReward r q ω +
            blockReward p (sq ω).select (T-n*(q+1)) (afterCover hmn q ω)) ≤
        2*(a*b^2)^(1/3 : ℝ)*(T : ℝ)^(2/3 : ℝ)+a*(qmin+2)+2*B+m

/-- Existence with all oracle premises discharged, together with the uniform
guarantees for each maximizing selector satisfying the proved span bounds. -/
def OracleRegretBounds : Prop := OracleStrongRegret ∧ OptimizedOracleStrongRegret ∧ StrongRegretBounds

end RestlessMatchings.MainRegret.Sharp
