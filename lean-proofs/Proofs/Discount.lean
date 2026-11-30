import Statements.Discount
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith

namespace RestlessMatchings.Discount
open Filter Topology Set

theorem vanishingDiscount : VanishingDiscount := by
  classical
  intro Z A _ _ _ r succ mass adj γ G v B Λ H hγ hG hv hspan hlocal hbell
  let u : ℕ → Option Z → ℝ := fun n i => i.elim (G n) (v n)
  let box : Option Z → Set ℝ := fun i => i.elim (Icc 0 H) (fun _ => Icc (-B) B)
  have hc : IsCompact (pi univ box) := isCompact_univ_pi (by
    intro i
    cases i <;> exact isCompact_Icc)
  have hin (n : ℕ) : u n ∈ pi univ box := by
    intro i _
    cases i with
    | none => exact hG n
    | some z => exact abs_le.mp (hv n z)
  obtain ⟨w, _, φ, hφ, conv⟩ := hc.tendsto_subseq hin
  have hg : Tendsto (fun n => G (φ n)) atTop (𝓝 (w none)) := tendsto_pi_nhds.mp conv none
  have hh (z : Z) : Tendsto (fun n => v (φ n) z) atTop (𝓝 (w (some z))) :=
    tendsto_pi_nhds.mp conv (some z)
  refine ⟨w none, fun z => w (some z), ?_, ?_, ?_⟩
  · intro z
    have right : Tendsto (fun n => bellman r succ mass (γ (φ n)) (v (φ n)) z)
        atTop (𝓝 (bellman r succ mass 1 (fun y => w (some y)) z)) := by
      apply Filter.Tendsto.finset_sup'_nhds_apply
      intro a _
      apply Tendsto.add tendsto_const_nhds
      apply Tendsto.mul (hγ.comp hφ.tendsto_atTop)
      apply tendsto_finset_sum
      intro y _
      exact tendsto_const_nhds.mul (hh y)
    exact tendsto_nhds_unique_of_eventuallyEq (hg.add (hh z)) right
      (Eventually.of_forall fun n => hbell (φ n) z)
  · intro x y
    exact le_of_tendsto_of_tendsto' ((hh x).sub (hh y)).abs tendsto_const_nhds
      (fun n => hspan (φ n) x y)
  · intro x y hadj
    exact le_of_tendsto_of_tendsto' ((hh x).sub (hh y)).abs tendsto_const_nhds
      (fun n => hlocal (φ n) x y hadj)

#print axioms vanishingDiscount
end RestlessMatchings.Discount
