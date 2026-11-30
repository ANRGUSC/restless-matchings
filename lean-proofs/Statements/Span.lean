import Statements.BiasPerturbation
import Statements.Horizon
import Mathlib.Data.Finset.Max

namespace RestlessMatchings.Span
open Prediction BiasPerturbation

/-- An edge's prediction is indexed by its information label. Each slot either
ages that label or replaces it with the newly observed state at age one. -/
structure Model (E : Type) (S T : E → Type) where
  law : (e : E) → T e → Law (S e)
  age : (e : E) → T e → T e
  record : (e : E) → S e → T e
  utility : (e : E) → S e → ℝ
  bounded : ∀ e, UnitTest (utility e)

variable {E : Type} {S T : E → Type}
abbrev Label (T : E → Type) := (e : E) → T e

/-- Predictive distance tested after every possible number of idle slots. -/
def Close (m : Model E S T) (e : E) (x y : T e) (d : ℝ) : Prop :=
  ∀ k : ℕ, TVLe (m.law e ((m.age e)^[k] x)) (m.law e ((m.age e)^[k] y)) d

def Lipschitz (m : Model E S T) (h : Label T → ℝ) (L : ℝ) : Prop :=
  ∀ i z z' d, 0 ≤ d → (∀ j, j ≠ i → z j = z' j) →
    Close m i (z i) (z' i) d → |h z - h z'| ≤ L*d

def ResetBound (m : Model E S T) (ρ : ℝ) : Prop :=
  ∀ i x y, Close m i (m.record i x) (m.record i y) ρ

noncomputable def process [DecidableEq E] {A : Type} (m : Model E S T)
    (edges : A → List E) : Horizon.Process (Label T) A where
  reward z a := reward (fun i => m.law i (z i)) m.utility (edges a)
  next z a := (productLaw (fun i => m.law i (z i)) (edges a)).map
    (nextLabel (fun i => m.age i (z i)) m.record (edges a))

noncomputable def step [DecidableEq E] {A : Type} [Fintype A] [Nonempty A]
    (m : Model E S T) (edges : A → List E) (γ : ℝ) (v : Label T → ℝ) (z : Label T) :=
  Finset.univ.sup' Finset.univ_nonempty fun a =>
    (process m edges).reward z a + γ * ((process m edges).next z a).mean v

noncomputable def value [DecidableEq E] {A : Type} [Fintype A] [Nonempty A]
    (m : Model E S T) (edges : A → List E) (γ : ℝ) : ℕ → Label T → ℝ
  | 0 => fun _ => 0
  | n+1 => step m edges γ (value m edges γ n)

/-- The finite-horizon observation-indexed span bound, uniform in the horizon
and the discount. Both the uncapped and capped models use the same statement. -/
def FiniteValueSpan : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] {S T : E → Type}
    [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    {A : Type} [Fintype A] [Nonempty A] (m : Model E S T) (edges : A → List E)
    (ρ γ : ℝ), 0 ≤ ρ → ρ < 1 → 0 ≤ γ → γ ≤ 1 → ResetBound m ρ →
    (∀ a, (edges a).Nodup) → ∀ n,
    Lipschitz m (value m edges γ n) (1-ρ)⁻¹ ∧
    ∀ z z', |value m edges γ n z - value m edges γ n z'| ≤ Fintype.card E * (1-ρ)⁻¹

end RestlessMatchings.Span
