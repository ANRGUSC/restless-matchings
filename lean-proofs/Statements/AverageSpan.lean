import Statements.FinitePlanner

namespace RestlessMatchings.Span
open Prediction

/-- The ACOE, its global span, single-edge span and finite-horizon bridge. -/
def ObservationIndexedBiasSpan : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] {S : E → Type}
    [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    {A : Type} [Fintype A] [Nonempty A] (edges : A → List E) (hn : ∀ a, (edges a).Nodup)
    (P : (e : E) → S e → Law (S e)) (μ : (e : E) → Law (S e))
    (r : (e : E) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (ρ : ℝ),
    0 ≤ ρ → ρ < 1 → (∀ e x y, TVLe (P e x) (P e y) ρ) →
    let m := FinitePlanner.model P μ r hr id
    let B := Fintype.card E * (1-ρ)⁻¹
    ∃ (g : ℝ) (h : Label (fun e => MainRegret.Label (S e)) → ℝ),
      (∀ z, g + h z = step m edges 1 h z) ∧
      (∀ z z', |h z - h z'| ≤ B) ∧
      BiasPerturbation.LabelOscillation h (1-ρ)⁻¹ ∧
      (∀ (v : Horizon.Optimum (process m edges)) n z, v.value n z ≤ n*g+B) ∧
      (∀ n z, value m edges 1 n z ≤ n*g+B) ∧
      ∃ π : Label (fun e => MainRegret.Label (S e)) → A, ∀ n z,
        |Horizon.rollout (process m edges) (fun _ => π) n z - n*g| ≤ B

end RestlessMatchings.Span
