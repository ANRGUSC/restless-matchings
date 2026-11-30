import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-! A finite distribution is used through its expectation. `Law.ofWeights`
embeds an ordinary nonnegative row of total mass one. Using expectations also
lets us push a finite observation law onto a possibly infinite label space. -/
namespace RestlessMatchings.Prediction

open scoped BigOperators

structure Law (α : Type) where
  mean : (α → ℝ) → ℝ
  constant : ∀ c : ℝ, mean (fun _ => c) = c
  mono : ∀ f g, (∀ x, f x ≤ g x) → mean f ≤ mean g
  add : ∀ f g, mean (fun x => f x + g x) = mean f + mean g
  scale : ∀ (c : ℝ) f, mean (fun x => c * f x) = c * mean f

namespace Law

noncomputable def ofWeights {α : Type} [Fintype α] (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) : Law α where
  mean f := ∑ x, w x * f x
  constant c := by rw [← Finset.sum_mul, hs, one_mul]
  mono _ _ h := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x)
  add _ _ := by simp only [mul_add, Finset.sum_add_distrib]
  scale c f := by simp only [Finset.mul_sum, mul_left_comm]

def point {α : Type} (x : α) : Law α where
  mean f := f x
  constant _ := rfl
  mono _ _ h := h x
  add _ _ := rfl
  scale _ _ := rfl

noncomputable def bind {α β : Type} (μ : Law α) (K : α → Law β) : Law β where
  mean f := μ.mean (fun x => (K x).mean f)
  constant c := by simp only [Law.constant]
  mono f g h := μ.mono _ _ fun x => (K x).mono f g h
  add f g := by simp only [Law.add]
  scale c f := by simp only [Law.scale]

noncomputable def map {α β : Type} (μ : Law α) (f : α → β) : Law β :=
  μ.bind fun x => point (f x)

end Law

def UnitTest {α : Type} (f : α → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

/-- Dual formulation of the bound on total variation for probability laws. -/
def TVLe {α : Type} (μ ν : Law α) (d : ℝ) : Prop :=
  ∀ f, UnitTest f → |μ.mean f - ν.mean f| ≤ d

/-- The probability-law contraction formulation of the Dobrushin coefficient. -/
def Contracts {α : Type} (K : α → Law α) (ρ : ℝ) : Prop :=
  ∀ μ ν d, TVLe μ ν d → TVLe (μ.bind K) (ν.bind K) (ρ * d)

noncomputable def predict {α : Type} (K : α → Law α) (μ : Law α) : ℕ → Law α
  | 0 => μ
  | d + 1 => (predict K μ d).bind K

/-- A selected observation vector, retaining the possibly different state
types of its constituent edges. A matching can be enumerated in any order. -/
def Observations {E : Type} (S : E → Type) : List E → Type
  | [] => Unit
  | e :: es => S e × Observations S es

noncomputable def productLaw {E : Type} {S : E → Type} (μ : (e : E) → Law (S e)) :
    (A : List E) → Law (Observations S A)
  | [] => Law.point ()
  | e :: es => (μ e).bind fun x => (productLaw μ es).map fun xs => (x, xs)

noncomputable def reward {E : Type} {S : E → Type}
    (μ : (e : E) → Law (S e)) (r : (e : E) → S e → ℝ) (A : List E) : ℝ :=
  (A.map (fun e => (μ e).mean (r e))).sum

/-- The paper's three inequalities. Δ ranges over all uniform row-TV bounds,
including the maximum row distance. At a label, `start` is a point mass at
the last observation or the common initial distribution of an unseen edge.
`update` is the deterministic label update for that label and action. -/
def PredictionAndMatching : Prop :=
  ∀ (E : Type) (S : E → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    (P Q : (e : E) → S e → Law (S e)) (ρ Δ : ℝ),
    0 ≤ ρ → ρ < 1 → 0 ≤ Δ →
    (∀ e x y, TVLe (Q e x) (Q e y) ρ) → (∀ e x, TVLe (P e x) (Q e x) Δ) →
    (∀ e x d, TVLe (predict (P e) (Law.point x) d)
      (predict (Q e) (Law.point x) d) ((1 - ρ)⁻¹ * Δ)) ∧
    ∀ (start : (e : E) → Law (S e)) (age : E → ℕ)
      (r : (e : E) → S e → ℝ), (∀ e, UnitTest (r e)) →
      ∀ (A : List E) (Z : Type) (update : Observations S A → Z),
      let p := fun e => predict (P e) (start e) (age e)
      let q := fun e => predict (Q e) (start e) (age e)
      |reward p r A - reward q r A| ≤ A.length * ((1 - ρ)⁻¹ * Δ) ∧
      TVLe ((productLaw p A).map update) ((productLaw q A).map update)
        (A.length * ((1 - ρ)⁻¹ * Δ))

end RestlessMatchings.Prediction
