import Statements.Padding
import Statements.Thresholds
import Mathlib.Tactic.NormNum

namespace RestlessMatchings.Padding
open Planning
noncomputable section

def valuable : ThresholdData Bool Bool where
  age b := if b then 2 else 1
  first := false
  first_age := rfl
  age_pos := by intro d; cases d <;> decide
  reward b := if b then 1 else 0
  factor := switch
  factor_mono := by
    intro s a _ b _ hab
    cases s <;> by_cases ha : 2 ≤ a <;> by_cases hb : 2 ≤ b <;>
      simp [switch,ha,hb] <;> first | omega | norm_num
  factor_pos := by intro s; cases s <;> norm_num [switch]
  weight s t := if s=t then 0 else 1
  weight_nonneg := by intro s t; split <;> norm_num
  connected := by
    intro s t
    by_cases h : s=t
    · subst t; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [h])
  endpoints := by
    intro s n hn
    by_cases h : n = 1
    · subst n; exact ⟨false,false,0,by norm_num,by norm_num,by norm_num,by simp⟩
    · have h2 : 2 ≤ n := by omega
      exact ⟨true,true,0,by norm_num,by norm_num,by simpa using (Nat.cast_le.mpr h2 : (2:ℕ) ≤ (n:ℝ)),
        by simp [switch,h2]⟩

def filler : ThresholdData Bool Bool := {valuable with reward := fun _ => 0}

/-- One user has price 1/7, the two channels have prices 1/7 and 0.
The local optimum of the valuable edge is positive, the filler is
discarded, and the valuable edge really does sometimes require padding. -/
def CounterexamplePrices : Prop :=
  let v := fun good : Bool => if good then (16/21:ℝ) else 0
  valuable.Minimizes (2/7) (1/7) ∧ filler.Minimizes (1/7) 0 ∧
  valuable.Feasible (2/7) (1/7) v ∧
  valuable.drift v true < 0 ∧ 0 < valuable.drift v false ∧
  valuable.slack (2/7) (1/7) v true 1 = 0 ∧
  0 < valuable.slack (2/7) (1/7) v false 1 ∧ valuable.slack (2/7) (1/7) v false 2 = 0

end
end RestlessMatchings.Padding
