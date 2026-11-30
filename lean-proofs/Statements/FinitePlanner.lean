import Statements.MainRegret
import Statements.Span

namespace RestlessMatchings.FinitePlanner
open Prediction MainRegret
noncomputable section

def age {S : Type} : Label S → Label S
  | .seen x t => .seen x (t+1)
  | .unseen t => .unseen (t+1)

/-- Evaluate predictions on actual labels. The fitted planner uses min(t,D),
so histories with the same capped labels have identical action scores. -/
def model {E : Type} {S : E → Type} (P : Kernel S) (prior : (e : E) → Law (S e))
    (r : (e : E) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (clock : ℕ → ℕ) :
    Span.Model E S (fun e => Label (S e)) where
  law e z := match z with
    | .seen x t => predict (P e) (Law.point x) (clock t)
    | .unseen t => predict (P e) (prior e) (clock t)
  age _ := age
  record _ x := .seen x 1
  utility := r
  bounded := hr

/-- The block comparison in the finite-planner corollary, with actual P,
fitted Q, and the reward obtained by deploying Q's backward-induction selector
under P. The final term is the paper's additive capping allowance. -/
def CappedBlockComparison : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] {S : E → Type}
    [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)] {A : Type} [Fintype A] [Nonempty A]
    (edges : A → List E) (H : ℕ), (∀ a, (edges a).Nodup) → (∀ a, (edges a).length ≤ H) →
    ∀ (P Q : Kernel S) (prior : (e : E) → Law (S e)) (r : (e : E) → S e → ℝ)
      (hr : ∀ e, UnitTest (r e)) (ρ Δ : ℝ) (D T : ℕ),
    0 ≤ ρ → ρ < 1 → 0 ≤ Δ → 0 < D → (T : ℝ)*ρ^D ≤ 1 →
    (∀ e x y, TVLe (Q e x) (Q e y) ρ) → (∀ e x, TVLe (P e x) (Q e x) Δ) →
    let p := Span.process (model P prior r hr id) edges
    let fitted := model Q prior r hr (fun t => min t D)
    let q := Span.process fitted edges
    ∀ (vp : Horizon.Optimum p) (vq : Horizon.Optimum q) (L : ℕ) (z : Span.Label (fun e => Label (S e))),
      L ≤ T →
      vp.value L z - Horizon.rollout p vq.select L z ≤
        2 * L * H * ((1-ρ)⁻¹ + ((1-ρ)⁻¹)^2) * Δ + 2 * H * (1 + (1-ρ)⁻¹)

end
end RestlessMatchings.FinitePlanner
