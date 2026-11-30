import Statements.OccupationEncoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RestlessMatchings.LocalPlanner

open Matrix
open scoped BigOperators
variable {S D : Type} [Fintype S] [Fintype D] [DecidableEq S]

theorem occupationEquations (age : D → ℕ) (P : S → D → S → ℚ) (x : Option (S × D) → ℝ) :
    (occupationMatrix age P).map (Rat.cast : ℚ → ℝ) *ᵥ x =
      (fun i : Option S => (occupationRhs i : ℝ)) ↔
    (x none + ∑ k, ∑ a, age a*x (some (k,a)) = 1) ∧
      ∀ j, ∑ k, ∑ a, x (some (k,a))*(P k a j : ℝ) = ∑ a, x (some (j,a)) := by
  have time : ((occupationMatrix age P).map (Rat.cast : ℚ → ℝ) *ᵥ x) none =
      x none + ∑ k, ∑ a, age a*x (some (k,a)) := by
    simp [mulVec,dotProduct,Fintype.sum_option,Fintype.sum_prod_type,occupationMatrix]
  have flow (j : S) : ((occupationMatrix age P).map (Rat.cast : ℚ → ℝ) *ᵥ x) (some j) =
      (∑ a, x (some (j,a))) - ∑ k, ∑ a, x (some (k,a))*(P k a j : ℝ) := by
    simp [mulVec,dotProduct,Fintype.sum_option,Fintype.sum_prod_type,occupationMatrix,
      apply_ite,sub_mul,mul_sub,Finset.sum_sub_distrib,ite_mul,mul_ite,Finset.sum_ite_irrel,mul_comm]
    rw [Finset.sum_comm]
    simp
  constructor
  · intro eq
    refine ⟨by simpa [occupationRhs] using time.symm.trans (congrFun eq none),?_⟩
    intro j
    have h := congrFun eq (some j)
    rw [flow] at h
    simp [occupationRhs] at h
    linarith
  · rintro ⟨ht,hf⟩
    funext i; cases i with
    | none => simpa [occupationRhs] using time.trans ht
    | some j => rw [flow,hf,sub_self]; simp [occupationRhs]

theorem occupationObjective (r : S → ℝ) (c : ℝ) (x : Option (S×D) → ℝ) :
    occupationCost r c ⬝ᵥ x =
      c*(∑ k, ∑ a, x (some (k,a))) - ∑ k, ∑ a, r k*x (some (k,a)) := by
  simp [dotProduct,Fintype.sum_option,Fintype.sum_prod_type,occupationCost,sub_mul,
    Finset.sum_sub_distrib,Finset.mul_sum]

theorem occupationEncoding : OccupationEncoding := by
  intro S D _ _ _ age P r c pos
  dsimp only
  let pack (y : Occupation age (fun i a j => (P i a j : ℝ))) : Option (S×D) → ℝ :=
    fun j => match j with
    | none => 1 - ∑ k, ∑ a, (age a : ℝ)*y.plays k a
    | some (k,a) => y.plays k a
  have valid (y : Occupation age (fun i a j => (P i a j : ℝ))) :
      0 ≤ pack y ∧ (occupationMatrix age P).map (Rat.cast : ℚ → ℝ) *ᵥ pack y =
        (fun i : Option S => (occupationRhs i : ℝ)) := by
    constructor
    · intro j; cases j with
      | none => exact sub_nonneg.mpr y.time
      | some j => exact y.nonneg j.1 j.2
    · apply (occupationEquations ..).mpr
      exact ⟨by simp [pack], y.flow⟩
  let idle : Occupation age (fun i a j => (P i a j : ℝ)) :=
    ⟨fun _ _ => 0,by simp,by simp,by simp⟩
  refine ⟨⟨_,valid idle⟩,?_,?_⟩
  · rintro x ⟨hx,heq⟩ j
    have ht := ((occupationEquations ..).mp heq).1
    have nonneg (i : S) (a : D) : 0 ≤ (age a : ℝ)*x (some (i,a)) := mul_nonneg (Nat.cast_nonneg _) (hx _)
    cases j with
    | none =>
      have h : 0 ≤ ∑ i, ∑ a, (age a : ℝ)*x (some (i,a)) :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ => nonneg i a))
      linarith
    | some j =>
      have weight : x (some j) ≤ (age j.2 : ℝ)*x (some j) :=
        le_mul_of_one_le_left (hx _) (by exact_mod_cast pos j.2)
      have a := Finset.single_le_sum (fun a _ => nonneg j.1 a) (Finset.mem_univ j.2)
      have b : (∑ a, (age a : ℝ)*x (some (j.1,a))) ≤
          ∑ i, ∑ a, (age a : ℝ)*x (some (i,a)) :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun a _ => nonneg i a))
          (Finset.mem_univ j.1)
      exact weight.trans (a.trans (b.trans (by linarith only [ht,show 0 ≤ x none from hx none])))
  · intro w
    constructor
    · rintro ⟨x,⟨hx,heq⟩,hcost⟩
      obtain ⟨ht,hf⟩ := (occupationEquations ..).mp heq
      have budget : ∑ k, ∑ a, (age a : ℝ)*x (some (k,a)) ≤ 1 :=
        by linarith only [ht,show 0 ≤ x none from hx none]
      let y : Occupation age (fun i a j => (P i a j : ℝ)) :=
        ⟨fun i a => x (some (i,a)),fun _ _ => hx _,budget,hf⟩
      refine ⟨y,?_⟩
      rw [occupationObjective] at hcost
      dsimp [rewardRate,playMass,y]
      linarith
    · rintro ⟨y,hy⟩
      refine ⟨pack y,valid y,?_⟩
      rw [occupationObjective]
      dsimp [pack]
      dsimp [rewardRate,playMass] at hy
      linarith

#print axioms occupationEncoding
end RestlessMatchings.LocalPlanner
