import Statements.Certificate
import Statements.Thresholds
import Mathlib.Data.Real.CompleteField

namespace RestlessMatchings.Planning

open RestlessMatchings.Prediction
noncomputable section

/-- At each pre-action label, the selector can randomize using its entire
own action and label history. A list stores earlier visits in reverse order. -/
abbrev HistoryPolicy (Z A : Type) := List (Z × A) → Z → Law A

def historyReward {Z A : Type} (m : Model Z A) (π : HistoryPolicy Z A) :
    ℕ → List (Z × A) → Z → ℝ
  | 0, _, _ => 0
  | n + 1, history, z => (π history z).mean fun a =>
      m.reward z a + (m.next z a).mean (historyReward m π n ((z, a) :: history))

/-- Supremum of long-run expected lower average rewards. The eventual lower
bound is the epsilon definition of the liminf, restricted to positive horizons. -/
def attainableRates {Z A : Type} (m : Model Z A) (z : Z) : Set ℝ :=
  {g | ∃ π : HistoryPolicy Z A, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    n * (g - ε) ≤ historyReward m π n [] z}

def optimalAverage {Z A : Type} (m : Model Z A) (z : Z) : ℝ :=
  sSup (attainableRates m z)

/-- The age-one distribution at each local state uses the same departure
factor and switching weights as the threshold LP. The expression below gives
the off-diagonal probabilities explicitly and obtains the diagonal by row sum. -/
def plannerEntry {S D : Type} [Fintype S] [DecidableEq S]
    (K : ThresholdData S D) (i : S) (n : ℕ) (j : S) : ℝ :=
  if i = j then 1 - K.factor i n * ∑ k, if i = k then 0 else K.weight i k
  else K.factor i n * K.weight i j

/-- The certificate transfer after initialization. Model q is explicitly
valued by the supremum over its history policies. State potentials are the
normalized dual optima used by BPM on the retained edges. -/
def BPMCertificateStatement : Prop :=
  ∀ {E A : Type} [DecidableEq E] {S T D : E → Type} [∀ e, Fintype (S e)]
    [∀ e, Nonempty (S e)] [∀ e, DecidableEq (S e)] [∀ e, Fintype (D e)]
    (design : InformationDesign E A S T)
    (P Q : ((e : E) → T e) → (e : E) → Law (S e))
    (H : ℕ) (Λ p₀ u α κ : ℝ), 0 ≤ Λ → 0 < p₀ → 0 ≤ u → 1 ≤ α →
    (∀ z e, TVLe (P z e) (Q z e) u) → (∀ e, UnitTest (design.reward e)) →
    (∀ a, (design.selected a).length ≤ H) →
    let p := observationModel design P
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
