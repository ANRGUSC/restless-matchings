import Statements.BPMCertificate

namespace RestlessMatchings.Planning
open RestlessMatchings.Prediction
noncomputable section

/-- Full oracle actions designate the same edges in the planner's partial
action family. Both the reward and the observation update use those edges. -/
def restrictActions {Z A Full : Type} (m : Model Z A) (designate : Full → A) : Model Z Full where
  reward z a := m.reward z (designate a)
  next z a := m.next z (designate a)

/-- Transfer from the gain over partial planner matchings to the true gain
over full assignments. The slot tested can be any partial matching. -/
def DesignatedCertificate : Prop :=
  ∀ {E A Full : Type} [DecidableEq E] {S T D : E → Type} [∀ e, Fintype (S e)]
    [∀ e, Nonempty (S e)] [∀ e, DecidableEq (S e)] [∀ e, Fintype (D e)]
    (design : InformationDesign E A S T) (designate : Full → A)
    (P Q : ((e : E) → T e) → (e : E) → Law (S e))
    (H : ℕ) (Λ p₀ u α κ : ℝ), 0 ≤ Λ → 0 < p₀ → 0 ≤ u → 1 ≤ α →
    (∀ z e, TVLe (P z e) (Q z e) u) → (∀ e, UnitTest (design.reward e)) →
    (∀ a, (design.selected a).length ≤ H) →
    let p := restrictActions (observationModel design P) designate
    let q := observationModel design Q
    ∀ (sp : Solution p) (B : ℝ), SpanAtMost sp.bias B →
    RestlessMatchings.BiasPerturbation.LabelOscillation sp.bias Λ →
    ∀ (z : (e : E) → T e) (a : A) (offset : ℝ)
      (K : (e : E) → ThresholdData (S e) (D e)) (c w : E → ℝ)
      (v : (e : E) → S e → ℝ) (last : (e : E) → T e → S e),
      (∀ e i, (K e).reward i = design.reward e i) →
      (∀ z' e g, (Q z' e).mean g =
        ∑ j, plannerEntry (K e) (last e (z' e)) (design.age z' e) j * g j) →
      (∀ e i j, p₀ ≤ plannerEntry (K e) i 1 j) →
      (∀ e ∈ design.selected a, 0 < w e ∧ (K e).Minimizes (c e) (w e) ∧
        (K e).Feasible (c e) (w e) (v e) ∧ (∀ i, 0 ≤ v e i) ∧ ∃ i, v e i = 0) →
      optimalAverage q z / α - κ ≤ chargedCredit offset (Q z) v (design.selected a) →
      sp.gain / α - H * u * ((1 + Λ) / α + 1 / p₀) - κ ≤
        chargedCredit offset (P z) v (design.selected a)

end
end RestlessMatchings.Planning
