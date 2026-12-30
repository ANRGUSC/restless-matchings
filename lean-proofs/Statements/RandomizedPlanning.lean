import Statements.Planning

namespace RestlessMatchings.Planning
open RestlessMatchings.Prediction RestlessMatchings.BiasPerturbation
noncomputable section

/-- Draw a fresh feasible action at each label. The action expectation encloses
both its reward and the expectation over its own next-label distribution. -/
def randomizedBlockReward {Z A : Type} (m : Model Z A) (π : Z → Law A) : ℕ → Z → ℝ
  | 0, _ => 0
  | n + 1, z => (π z).mean (score m (randomizedBlockReward m π n) z)

/-- Proposition 2. The same stationary action law is used in both models.
The Poisson equation holds in expectation, with no actionwise gain assumption.
Finite probability vectors are represented by Law.ofWeights. -/
def RandomizedPlanningStatement : Prop :=
  ∀ {E A : Type} [DecidableEq E] {S T : E → Type} [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    (design : InformationDesign E A S T) (P Q : (e : E) → S e → Law (S e))
    (H : ℕ) (ρ δ : ℝ), 0 ≤ ρ → ρ < 1 → 0 ≤ δ →
    (∀ e x y, TVLe (Q e x) (Q e y) ρ) → (∀ e x, TVLe (P e x) (Q e x) δ) →
    (∀ e, UnitTest (design.reward e)) → (∀ a, (design.selected a).length ≤ H) →
    let p := informationModel design P
    let q := informationModel design Q
    let Λ := (1 - ρ)⁻¹
    ∀ (sp : Solution p) (sq : Solution q) (π : ((e : E) → T e) → Law A)
      (gπ : ℝ) (u : ((e : E) → T e) → ℝ) (B ε b : ℝ),
      SpanAtMost sp.bias B → LabelOscillation sp.bias Λ → SpanAtMost sq.bias B →
      SpanAtMost u B → 0 ≤ b → LabelOscillation u b →
      sq.gain - ε ≤ gπ → (∀ z, gπ + u z = (π z).mean (score q u z)) →
      ∀ (L : ℕ) (z : (e : E) → T e),
        L * sp.gain - randomizedBlockReward p π L z ≤ B + L * ε + L * H * Λ * (2 + Λ + b) * δ

end
end RestlessMatchings.Planning
