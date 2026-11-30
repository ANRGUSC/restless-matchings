import Statements.Prediction
import Mathlib.Logic.Function.Basic

namespace RestlessMatchings.BiasPerturbation
open RestlessMatchings.Prediction

/-- Changing one observed edge in a selected vector changes the test by at most b. -/
def CoordinateOscillation {E : Type} {S : E → Type} :
    (A : List E) → (Observations S A → ℝ) → ℝ → Prop
  | [], _, _ => True
  | _ :: es, f, b =>
    (∀ x y xs, |f (x, xs) - f (y, xs)| ≤ b) ∧
    (∀ x, CoordinateOscillation es (fun xs => f (x, xs)) b)

/-- Labels on unselected edges follow a common deterministic aging update.
A selected observation replaces the corresponding coordinate of this base. -/
noncomputable def nextLabel {E : Type} [DecidableEq E] {S T : E → Type}
    (base : (e : E) → T e) (record : (e : E) → S e → T e) :
    (A : List E) → Observations S A → ((e : E) → T e)
  | [], _ => base
  | e :: es, (x, xs) => Function.update (nextLabel base record es xs) e (record e x)

/-- The single-coordinate part of the bias-span lemma. The label space can be infinite. -/
def LabelOscillation {E : Type} {T : E → Type} (h : ((e : E) → T e) → ℝ) (b : ℝ) : Prop :=
  ∀ (i : E) z z', (∀ j, j ≠ i → z j = z' j) → |h z - h z'| ≤ b

/-- The source lemma as a uniform inequality. The second conjunct bounds every
term whose supremum defines c-sharp. The bias h ranges over either model's
bias (indeed, any bias satisfying the one-edge conclusion of the span lemma). -/
def ComponentwiseBiasPerturbation : Prop :=
  ∀ (E : Type) [DecidableEq E] (S T : E → Type) [∀ e, Fintype (S e)]
    [∀ e, Nonempty (S e)] (P Q : (e : E) → S e → Law (S e))
    (ρ Δ : ℝ) (ε : E → ℝ), 0 ≤ ρ → ρ < 1 → 0 ≤ Δ →
    (∀ e, 0 ≤ ε e) → (∀ e, ε e ≤ Δ) →
    (∀ e x y, TVLe (Q e x) (Q e y) ρ) →
    (∀ e x, TVLe (P e x) (Q e x) (ε e)) →
    ∀ (start : (e : E) → Law (S e)) (age : E → ℕ)
      (base : (e : E) → T e) (record : (e : E) → S e → T e)
      (h : ((e : E) → T e) → ℝ) (r : (e : E) → S e → ℝ),
      LabelOscillation h (1 - ρ)⁻¹ → (∀ e, UnitTest (r e)) →
      ∀ (A : List E) (H : ℕ), A.length ≤ H →
      let Λ := (1 - ρ)⁻¹
      let p := fun e => predict (P e) (start e) (age e)
      let q := fun e => predict (Q e) (start e) (age e)
      let f := fun obs => h (nextLabel base record A obs)
      let biasError := |(productLaw p A).mean f - (productLaw q A).mean f|
      biasError ≤ Λ ^ 2 * (A.map ε).sum ∧
      |reward p r A - reward q r A| + biasError ≤ H * (Λ + Λ ^ 2) * Δ

end RestlessMatchings.BiasPerturbation
