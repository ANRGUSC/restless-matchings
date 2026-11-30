import Statements.Prediction

namespace RestlessMatchings.Horizon

open Prediction

/-- One action's expected reward and continuation, at a common information label. -/
structure Process (Z A : Type) where
  reward : Z → A → ℝ
  next : Z → A → Law Z

noncomputable def backup {Z A : Type} (m : Process Z A) (v : Z → ℝ) (z : Z) (a : A) :=
  m.reward z a + (m.next z a).mean v

/-- A finite-horizon Bellman solution, written without a maximum over an empty action set.
The selector at index n is used when n+1 decisions remain. -/
structure Optimum {Z A : Type} (m : Process Z A) where
  value : ℕ → Z → ℝ
  select : ℕ → Z → A
  zero : ∀ z, value 0 z = 0
  upper : ∀ n z a, backup m (value n) z a ≤ value (n+1) z
  equality : ∀ n z, value (n+1) z = backup m (value n) z (select n z)

noncomputable def rollout {Z A : Type} (m : Process Z A) (π : ℕ → Z → A) : ℕ → Z → ℝ
  | 0, _ => 0
  | n+1, z => backup m (rollout m π n) z (π n z)

/-- The backward-induction step in the finite-planner corollary. The hypothesis is
one-step error on the fitted optimal continuations; both horizon comparisons are conclusions. -/
def FinitePlanningComparison : Prop :=
  ∀ {Z A : Type} (p q : Process Z A) (vp : Optimum p) (vq : Optimum q) (K : ℝ),
    (∀ n z a, |backup p (vq.value n) z a - backup q (vq.value n) z a| ≤ K) →
    ∀ n z, |vp.value n z - vq.value n z| ≤ n*K ∧
      vp.value n z - rollout p vq.select n z ≤ 2*n*K

/-- The finite-horizon bridge in the span lemma, assuming its bounded ACOE bias. -/
def BiasBridge : Prop :=
  ∀ {Z A : Type} (p : Process Z A) (vp : Optimum p) (g B : ℝ) (h : Z → ℝ),
    (∀ z a, backup p h z a ≤ g+h z) → (∀ x y, h x-h y ≤ B) →
    ∀ n z, vp.value n z ≤ n*g+B

end RestlessMatchings.Horizon
