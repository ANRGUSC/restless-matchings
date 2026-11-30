import Statements.Prediction
import Statements.MainRegret
import Statements.Redraw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

namespace RestlessMatchings.PhysicalPadding
open scoped BigOperators
noncomputable section

abbrev State {E : Type} (S : E → Type) := (e : E) → S e
abbrev Weights {E : Type} (S : E → Type) := (e : E) → S e → ℝ
abbrev Obs {E : Type} (S : E → Type) (A : Finset E) := (e : A) → S e

structure Controller (E : Type) (S : E → Type) (Z A : Type) [Fintype A] where
  policy : Z → A → ℝ
  nonneg : ∀ z a, 0 ≤ policy z a
  normalized : ∀ z, ∑ a, policy z a = 1
  retained : Z → A → Finset E
  padded : Z → A → Finset E
  contains : ∀ z a, retained z a ⊆ padded z a
  update : (z : Z) → (a : A) → Obs S (retained z a) → Z

variable {E Z A : Type} {S : E → Type} [Fintype E] [DecidableEq E]
variable [∀ e, Fintype (S e)] [∀ e, DecidableEq (S e)] [Fintype A]

def read (M : Finset E) (x : State S) : Obs S M := fun e => x e

def discard {M B : Finset E} (incl : M ⊆ B) (y : Obs S B) : Obs S M :=
  fun e => y ⟨e.val,incl e.property⟩

def joint (μ : Weights S) (x : State S) := ∏ e, μ e (x e)

def observed (μ : Weights S) (M : Finset E) (o : Obs S M) :=
  ∏ e, if h : e ∈ M then μ e (o ⟨e,h⟩) else 1

/-- Retained observations reset exactly their own coordinates. Discarded
padding observations do not enter this distribution. -/
def posterior (μ : Weights S) (M : Finset E) (o : Obs S M) : Weights S :=
  fun e s => if h : e ∈ M then (if s=o ⟨e,h⟩ then 1 else 0) else μ e s

def tick (P : (e : E) → S e → S e → ℝ) (μ : Weights S) : Weights S :=
  fun e y => ∑ x, μ e x * P e x y

/-- The paper's last-state/age formula, including the known initial row
when a channel has never supplied a retained observation. -/
def ageBeliefs (P : (e : E) → Matrix (S e) (S e) ℝ) (prior : Weights S)
    (z : (e : E) → MainRegret.Label (S e)) : Weights S := fun e y =>
  match z e with
  | .seen x n => (P e ^ n) x y
  | .unseen n => ∑ x, prior e x * (P e ^ n) x y

def updateAge (M : Finset E) (o : Obs S M) (z : (e : E) → MainRegret.Label (S e)) :
    (e : E) → MainRegret.Label (S e) := fun e =>
  if he : e∈M then .seen (o ⟨e,he⟩) 1
  else match z e with
    | .seen x n => .seen x (n+1)
    | .unseen n => .unseen (n+1)

def productMean (μ : Weights S) (f : State S → ℝ) := ∑ x, joint μ x * f x

/-- Full hidden-state simulation. Every channel transitions once after each
slot. The policy reads the padded observations and drops the extra entries
before updating its memory; independent coins select the action. -/
def physical (P : (e : E) → S e → S e → ℝ) (c : Controller E S Z A)
    (r : Weights S) (charge : Z → A → Finset E) (terminal : Z → State S → ℝ) :
    ℕ → Z → State S → ℝ
  | 0,z,x => terminal z x
  | n+1,z,x => ∑ a, c.policy z a *
      ((∑ e ∈ charge z a, r e (x e)) +
        productMean (fun e => P e (x e))
          (physical P c r charge terminal n (c.update z a (discard (c.contains z a) (read (c.padded z a) x)))))

/-- Retained-observation filter. It charges the expected physical reward on
every scored edge, including padding, before sampling the retained vector. -/
def filtered (P : (e : E) → S e → S e → ℝ) (c : Controller E S Z A)
    (r : Weights S) (charge : Z → A → Finset E) (terminal : Z → State S → ℝ) :
    ℕ → Z → Weights S → ℝ
  | 0,z,μ => productMean μ (terminal z)
  | n+1,z,μ => ∑ a, c.policy z a *
      ((∑ e ∈ charge z a, ∑ s, μ e s*r e s) +
        ∑ o : Obs S (c.retained z a), observed μ (c.retained z a) o *
          filtered P c r charge terminal n (c.update z a o) (tick P (posterior μ (c.retained z a) o)))

/-- Finite-horizon filtering identity and reward domination for autonomous
independent channels. The arbitrary controller memory can record the full
action/retained-observation history; a terminal test can probe that history
and the complete terminal hidden state simultaneously. -/
def PhysicalPaddingEquivalence : Prop :=
  ∀ (E Z A : Type) (S : E → Type) [Fintype E] [DecidableEq E]
    [∀ e, Fintype (S e)] [∀ e, DecidableEq (S e)] [Fintype A]
    (P : (e : E) → S e → S e → ℝ), (∀ e x y, 0 ≤ P e x y) → (∀ e x, ∑ y, P e x y = 1) →
    ∀ (c : Controller E S Z A) (μ : Weights S), (∀ e x, 0 ≤ μ e x) → (∀ e, ∑ x, μ e x = 1) →
    ∀ (r : Weights S) (n : ℕ) (z : Z) (terminal : Z → State S → ℝ),
    (∀ charge, productMean μ (physical P c r charge terminal n z) =
      filtered P c r charge terminal n z μ) ∧
    ((∀ e x, 0 ≤ r e x) →
      filtered P c r c.retained terminal n z μ ≤ productMean μ (physical P c r c.padded terminal n z))

end
end RestlessMatchings.PhysicalPadding
