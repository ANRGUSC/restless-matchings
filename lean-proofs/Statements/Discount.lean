import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Sequences

namespace RestlessMatchings.Discount
open Filter Topology

/-- A finite-successor Bellman operator on the paper's countable label space. -/
noncomputable def bellman {Z A : Type} [Fintype A] [Nonempty A] (r : Z → A → ℝ)
    (succ : Z → A → Finset Z) (mass : Z → A → Z → ℝ) (γ : ℝ) (h : Z → ℝ) (z : Z) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun a => r z a + γ * ∑ y ∈ succ z a, mass z a y * h y)

/-- The compactness passage of Lemma 3. The inputs are the centered discounted
equations and their uniform oscillation bounds, which the coupling must supply. -/
def VanishingDiscount : Prop :=
  ∀ {Z A : Type} [Countable Z] [Fintype A] [Nonempty A] (r : Z → A → ℝ)
    (succ : Z → A → Finset Z) (mass : Z → A → Z → ℝ) (adj : Z → Z → Prop)
    (γ G : ℕ → ℝ) (v : ℕ → Z → ℝ) (B Λ H : ℝ),
    Tendsto γ atTop (𝓝 1) → (∀ n, 0 ≤ G n ∧ G n ≤ H) →
    (∀ n z, |v n z| ≤ B) → (∀ n x y, |v n x - v n y| ≤ B) →
    (∀ n x y, adj x y → |v n x - v n y| ≤ Λ) →
    (∀ n z, G n + v n z = bellman r succ mass (γ n) (v n) z) →
    ∃ (g : ℝ) (h : Z → ℝ), (∀ z, g + h z = bellman r succ mass 1 h z) ∧
      (∀ x y, |h x - h y| ≤ B) ∧ (∀ x y, adj x y → |h x - h y| ≤ Λ)

end RestlessMatchings.Discount
