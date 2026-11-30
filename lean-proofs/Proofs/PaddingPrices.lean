import Statements.PaddingPrices
import Mathlib.Tactic.Linarith

namespace RestlessMatchings.Padding
open Planning
noncomputable section

private theorem drift (v : Bool → ℝ) (s : Bool) : valuable.drift v s = v (!s) - v s := by
  have univBool : (Finset.univ : Finset Bool) = {false,true} := by decide
  cases s <;> simp [ThresholdData.drift,valuable,univBool]

theorem counterexamplePrices : CounterexamplePrices := by
  let v := fun good : Bool => if good then (16/21:ℝ) else 0
  have feasible : valuable.Feasible (2/7) (1/7) v := by
    intro i n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    by_cases h : 2 ≤ n
    · have h' : (2:ℝ) ≤ n := by exact_mod_cast h
      simp only [ThresholdData.slack, drift]
      cases i <;> norm_num [valuable,switch,h,v] <;> linarith
    · have hn1 : n=1 := by omega
      subst n
      simp only [ThresholdData.slack, drift]
      cases i <;> norm_num [valuable,switch,v]
  have minimal : valuable.Minimizes (2/7) (1/7) := by
    refine ⟨⟨by norm_num,v,feasible⟩, ?_⟩
    rintro w ⟨_,u,ok⟩
    have g := ok true 1 (by decide)
    have b := ok false 2 (by decide)
    simp only [ThresholdData.slack, drift] at g b
    norm_num [valuable,switch] at g b
    linarith
  have zero : filler.Minimizes (1/7) 0 := by
    refine ⟨⟨le_rfl,fun _ => 0,?_⟩, fun _ h => h.1⟩
    intro i n hn
    norm_num [ThresholdData.slack,ThresholdData.drift,filler]
  refine ⟨minimal,zero,feasible,?_,?_,?_,?_,?_⟩ <;>
    simp only [ThresholdData.slack, drift] <;> norm_num [valuable,switch,v]

#print axioms counterexamplePrices
end
end RestlessMatchings.Padding
