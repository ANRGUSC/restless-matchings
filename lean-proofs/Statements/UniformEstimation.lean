import Statements.Estimation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt

namespace RestlessMatchings.Estimation
open RestlessMatchings.Prediction

/-- Use the observed transition frequencies at visited origins. At an unvisited
origin use a point mass at the origin; the confidence event excludes this case. -/
noncomputable def empirical {S : Type} (a : S) (F : S → Prop) (s : S)
    (q : ℕ) (ys : Steps S q) : ℝ :=
  if departures a s q ys = 0 then indicator F a
  else centered a F 0 s q ys / departures a s q ys

abbrev RowValues {E : Type} (S : E → Type) := (e : E) → S e → Finset (S e) → ℝ

/-- Simultaneous maximum-row total-variation bound in the finite subset representation. -/
def RowsWithin {E : Type} {S : E → Type} (u v : RowValues S) (r : ℝ) : Prop :=
  ∀ e a F, |u e a F - v e a F| ≤ r

/-- Explicit tail form of the projected CCM row estimate. The coupling of
the exploration blocks across edges is arbitrary; the marginal of each block
must consist of q consecutive transitions of the true edge kernel, from any
initial distribution. A nearest feasible projection is as close to the
empirical rows as the feasible true kernel in maximum row TV. -/
def ProjectedEstimationTail : Prop :=
  ∀ (E Ω : Type) [Fintype E] (S : E → Type) [∀ e, Fintype (S e)]
    [∀ e, DecidableEq (S e)] (D : ℕ) (hD : ∀ e, Fintype.card (S e) ≤ D)
    (P : (e : E) → S e → Law (S e)) (p₀ : ℝ), 0 < p₀ →
    (∀ e x a, p₀ ≤ probability (P e x) (· = a)) →
    ∀ (n : ℕ), 0 < n → ∀ (μ : Law Ω) (initial : (e : E) → Law (S e))
      (obs : (e : E) → Ω → S e × Steps (S e) (n+1)),
      (∀ e (f : S e × Steps (S e) (n+1) → ℝ),
        μ.mean (fun ω => f (obs e ω)) =
        (initial e).mean (fun x => (paths (P e) x (n+1)).mean (fun ys => f (x,ys)))) →
      let truth : RowValues S := fun e a F => probability (P e a) (· ∈ F)
      let raw : Ω → RowValues S := fun ω e a F =>
        empirical a (· ∈ F) (obs e ω).1 (n+1) (obs e ω).2
      ∀ (fit : Ω → RowValues S),
        (∀ ω b, RowsWithin (raw ω) truth b → RowsWithin (raw ω) (fit ω) b) →
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        probability μ (fun ω => ¬ RowsWithin (fit ω) truth (2*r)) ≤
        Fintype.card E * D * (Real.exp (-p₀*n/8) +
          2^D * (2 * Real.exp (-(p₀*n/2)*r^2/8)))

/-- Lemma "Uniform transition estimation" with c₀ = 12, c₁ = 32, c₂ = 4.
q counts transitions and D is the manuscript's upper bound S on edge state
counts. A projection may use any tie-breaking rule satisfying nearest fit. -/
def UniformTransitionEstimation : Prop :=
  ∀ (E Ω : Type) [Fintype E] [Nonempty E] (S : E → Type)
    [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)] [∀ e, DecidableEq (S e)]
    (D q : ℕ) (hD : ∀ e, Fintype.card (S e) ≤ D)
    (P : (e : E) → S e → Law (S e)) (p₀ δ : ℝ), 0 < p₀ →
    (∀ e x a, p₀ ≤ probability (P e x) (· = a)) → 0 < δ → δ < 1 →
    let X := Real.log (4 * (Fintype.card E : ℝ) * D / δ)
    32 * p₀⁻¹ * X ≤ q →
    ∀ (μ : Law Ω) (initial : (e : E) → Law (S e)) (obs : (e : E) → Ω → S e × Steps (S e) q),
      (∀ e (f : S e × Steps (S e) q → ℝ), μ.mean (fun ω => f (obs e ω)) =
        (initial e).mean (fun x => (paths (P e) x q).mean (fun ys => f (x,ys)))) →
      let truth : RowValues S := fun e a F => probability (P e a) (· ∈ F)
      let raw : Ω → RowValues S := fun ω e a F => empirical a (· ∈ F) (obs e ω).1 q (obs e ω).2
      ∀ (fit : Ω → RowValues S),
        (∀ ω b, RowsWithin (raw ω) truth b → RowsWithin (raw ω) (fit ω) b) →
        1 - δ ≤ probability μ (fun ω =>
          RowsWithin (fit ω) truth (12 * Real.sqrt ((D + X) / (p₀ * q))))

end RestlessMatchings.Estimation
