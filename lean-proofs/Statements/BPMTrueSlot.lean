import Statements.BPMScheduler

namespace RestlessMatchings.Planning.BPM

open RestlessMatchings.Prediction RestlessMatchings.BiasPerturbation
open scoped BigOperators
noncomputable section

/-- The implemented BPM step under the true law after clearing. The bias
and age-one local span are provided by the bias-span and certificate
lemmas. The residual here is absolute and may be nonzero when B is tiny. -/
def TrueSlotStatement : Prop :=
  ∀ {U V E A : Type} [Fintype U] [Fintype V] [Fintype E] [DecidableEq U] [DecidableEq V]
    [DecidableEq E] {S : E → Type} [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    (P Q : Channels E S) (acts : A → Finset E) (left : E → U) (right : E → V)
    (p : Prices S) (pL : U → ℝ) (pR : V → ℝ) (s : Schedule p left right)
    (sp : Solution (P.model acts)) (H : ℕ) (u Λ p₀ ξ B₀ : ℝ),
    P.reward = Q.reward → (∀ a, Matching left right (acts a)) →
    (∀ a, (acts a).card ≤ H) → (∀ y, (s.choose y).card ≤ H) →
    (∀ v, 0 ≤ pL v) → (∀ v, 0 ≤ pR v) → LocalRules Q p left right pL pR →
    0 ≤ u → 0 ≤ Λ → 0 < p₀ → (∀ z e, TVLe (P.predictive z e) (Q.predictive z e) u) →
    SpanAtMost sp.bias B₀ → LabelOscillation sp.bias Λ →
    (∀ e, 0 < p.w e → ∀ i j, |p.v e i - p.v e j| ≤ 1 / p₀) →
    residualNorm left right p.w pL pR ≤ ξ →
    ∀ y, let φ := fun z : {z : Labels S // p.Valid left right z} =>
      globalPotential (p.lowerLocal Q) z.val
    sp.gain / 3 - H * u * ((1 + Λ) / 3 + 1 / p₀) - 4 * ξ / 3 ≤
      score (s.model P) φ y () - φ y

end
end RestlessMatchings.Planning.BPM
