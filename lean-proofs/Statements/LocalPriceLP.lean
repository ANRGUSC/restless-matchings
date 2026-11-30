import Statements.Thresholds
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

namespace RestlessMatchings.Planning.LocalLP
open scoped BigOperators
noncomputable section

structure Input (S D : Type) where
  age : D → ℕ
  reward : S → ℚ
  switch : S → D → ℚ
  weight : S → S → ℚ

/-- The price coefficient, state-potential coefficients, and right hand side
of one finite rational LP inequality. -/
def row {S D : Type} [Fintype S] [DecidableEq S] (m : Input S D) (c : ℚ) :
    Option (S × D) → ℚ × (S → ℚ) × ℚ
  | none => (-1,fun _ => 0,0)
  | some (i,d) => (-(m.age d : ℚ),
      fun j => m.switch i d * (m.weight i j - if j=i then ∑ k, m.weight i k else 0),
      c-m.reward i)

def LPFeasible {S D : Type} [Fintype S] [DecidableEq S] (m : Input S D) (c : ℚ)
    (w : ℝ) (v : S → ℝ) : Prop :=
  ∀ k, let a := row m c k
       (a.1:ℝ)*w + (∑ j, (a.2.1 j:ℝ)*v j) ≤ (a.2.2:ℝ)

def LocalPriceReduction : Prop :=
  ∀ (S D : Type) [Fintype S] [Fintype D] [DecidableEq S]
    (K : ThresholdData S D) (m : Input S D) (c : ℚ),
    K.age=m.age → (∀ i, K.reward i = (m.reward i:ℝ)) →
    (∀ i d, K.factor i (K.age d) = (m.switch i d:ℝ)) →
    (∀ i j, K.weight i j = (m.weight i j:ℝ)) →
    (∀ (w : ℝ) (v : S → ℝ), LPFeasible m c w v ↔ 0 ≤ w ∧ K.Feasible c w v) ∧
    (∀ w, K.Minimizes c w ↔ IsLeast {h : ℝ | ∃ v, LPFeasible m c h v} w) ∧
    Fintype.card (Option S)=Fintype.card S+1 ∧
    Fintype.card (Option (S × D))=Fintype.card S*Fintype.card D+1

end
end RestlessMatchings.Planning.LocalLP
