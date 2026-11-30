import Statements.Planning

namespace RestlessMatchings.Planning

open RestlessMatchings.Prediction RestlessMatchings.BiasPerturbation
open scoped BigOperators
noncomputable section

/-- An upper bound on the long-run expected reward of any stationary selector.
The paper applies the occupation relaxation to obtain such a bound. -/
def UpperGain {Z A : Type} (m : Model Z A) (g : ℝ) : Prop :=
  ∀ (π : Z → A) (z : Z) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    blockReward m π n z ≤ n * (g + ε)

/-- A planner may use arbitrary age-indexed predictive rows, even when they
are not powers of a Markov matrix. -/
def observationModel {E A : Type} [DecidableEq E] {S T : E → Type}
    (design : InformationDesign E A S T)
    (rows : ((e : E) → T e) → (e : E) → Law (S e)) : Model ((e : E) → T e) A where
  reward z a := Prediction.reward (rows z) design.reward (design.selected a)
  next z a := (productLaw (rows z) (design.selected a)).map
    (nextLabel (design.ageBase z) design.record (design.selected a))

/-- Charged reward plus expected drift at an initialized slot. The fixed
offset includes the previous-state charge, old potential, and idle-edge
terms. Each selected edge resets to age one, contributing its state potential. -/
def chargedCredit {E : Type} {S : E → Type} (offset : ℝ) (rows : (e : E) → Law (S e))
    (v : (e : E) → S e → ℝ) (M : List E) : ℝ :=
  offset + Prediction.reward rows v M

/-- Planning-certificate transfer. `minRow` is the age-one row at a
minimum-potential state. The potential has been shifted to have minimum zero.
Its age-one feasibility gives the bound on the `minRow` mean. -/
def CertificateStatement : Prop :=
  ∀ {E A : Type} [DecidableEq E] {S T : E → Type} [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    (design : InformationDesign E A S T)
    (P Q : ((e : E) → T e) → (e : E) → Law (S e))
    (H : ℕ) (Λ p₀ u α κ gplan : ℝ),
    0 ≤ Λ → 0 < p₀ → 0 ≤ u → 1 ≤ α →
    (∀ z e, TVLe (P z e) (Q z e) u) → (∀ e, UnitTest (design.reward e)) →
    (∀ a, (design.selected a).length ≤ H) →
    let p := observationModel design P
    let q := observationModel design Q
    ∀ (sp : Solution p) (B : ℝ), SpanAtMost sp.bias B → LabelOscillation sp.bias Λ →
    UpperGain q gplan →
    ∀ (z : (e : E) → T e) (a : A) (offset : ℝ) (v minRow : (e : E) → S e → ℝ),
      (∀ e x, 0 ≤ v e x) → (∀ e x, p₀ ≤ minRow e x) →
      (∀ e, (∑ x, minRow e x * v e x) ≤ 1) →
      gplan / α - κ ≤ chargedCredit offset (Q z) v (design.selected a) →
      sp.gain / α - H * u * ((1 + Λ) / α + 1 / p₀) - κ ≤
        chargedCredit offset (P z) v (design.selected a)

end
end RestlessMatchings.Planning
