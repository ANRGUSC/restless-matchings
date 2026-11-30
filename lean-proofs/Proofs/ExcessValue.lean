import Statements.ExcessValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RestlessMatchings.LocalPlanner

open scoped BigOperators

theorem excessValueProperties : ExcessValueProperties := by
  intro K A _ _ age P r ha hr
  let X := Occupation age P
  let zero : X :=
    { plays := fun _ _ => 0
      nonneg := fun _ _ => le_rfl
      time := by simp
      flow := fun _ => by simp }
  let f (x : X) (c : ℝ) := rewardRate r x - c * playMass x
  let F := excessValue age P r
  have nonempty (c : ℝ) : (Set.range (fun x : X => f x c)).Nonempty := ⟨_, zero, rfl⟩
  have hmass (x : X) : 0 ≤ playMass x ∧ playMass x ≤ 1 := by
    refine ⟨Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun a _ => x.nonneg k a)), ?_⟩
    apply le_trans _ x.time
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro a _
    have ha' : (1 : ℝ) ≤ age a := by exact_mod_cast ha a
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha' (x.nonneg k a)
  have hreward (x : X) : rewardRate r x ≤ playMass x := by
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro a _
    simpa using mul_le_mul_of_nonneg_right (hr k) (x.nonneg k a)
  have hbounded (c : ℝ) : BddAbove (Set.range (fun x : X => f x c)) := by
    refine ⟨1 + |c|, ?_⟩
    rintro t ⟨x,rfl⟩
    dsimp only [f]
    have h := mul_le_mul_of_nonneg_right (neg_le_abs c) (hmass x).1
    have h' := mul_le_mul_of_nonneg_left (hmass x).2 (abs_nonneg c)
    linarith [hreward x, (hmass x).2]
  have hle (x : X) (c : ℝ) : f x c ≤ F c :=
    le_csSup (hbounded c) ⟨x,rfl⟩
  have hup (c b : ℝ) (hb : ∀ x : X, f x c ≤ b) : F c ≤ b :=
    csSup_le (nonempty c) (by rintro t ⟨x,rfl⟩; exact hb x)
  refine ⟨?_, ?_, ?_⟩
  · intro c
    have h := hle zero c
    simpa [zero, f, playMass, rewardRate] using h
  · intro a b hab
    constructor
    · apply sub_nonneg.mpr
      apply hup
      intro x
      apply le_trans _ (hle x a)
      dsimp only [f]
      linarith [mul_le_mul_of_nonneg_right hab (hmass x).1]
    · apply sub_le_iff_le_add.mpr
      apply hup
      intro x
      have hp := hle x b
      dsimp only [f] at hp ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (hmass x).2)]
  · intro a b u v hu hv huv
    apply hup
    intro x
    have h₁ := mul_le_mul_of_nonneg_left (hle x a) hu
    have h₂ := mul_le_mul_of_nonneg_left (hle x b) hv
    calc
      _ = u * f x a + v * f x b := by
        dsimp only [f]
        calc
          _ = (u+v) * rewardRate r x - (u*a + v*b) * playMass x := by rw [huv, one_mul]
          _ = _ := by ring
      _ ≤ _ := add_le_add h₁ h₂

#print axioms excessValueProperties

end RestlessMatchings.LocalPlanner
