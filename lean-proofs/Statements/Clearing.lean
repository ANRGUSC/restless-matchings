import Statements.BPMScheduler

namespace RestlessMatchings.Planning.BPM

open scoped BigOperators
noncomputable section

/-- Survival of the hitting time of a bad state under consecutive plays.
At time zero the starting state has already been observed. -/
def survive {S : Type} [Fintype S] (P : S → S → ℝ) (bad : S → Bool) : ℕ → S → ℝ
  | 0, i => if bad i then 0 else 1
  | n + 1, i => if bad i then 0 else ∑ j, P i j * survive P bad n j

/-- The expected truncated number of further consecutive plays to a bad
observation is uniformly bounded on a finite strongly connected age-one
chain. Summing these probabilities is the tail-sum formula. -/
def ClearingStatement : Prop :=
  ∀ {S : Type} [Fintype S] (P : S → S → ℝ) (bad : S → Bool),
    (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
    (∃ s, bad s = true) → (∀ i j, Relation.ReflTransGen (fun x y => 0 < P x y) i j) →
    ∃ B : ℝ, ∀ i T, (∑ n ∈ Finset.range T, survive P bad n i) ≤ B

end
end RestlessMatchings.Planning.BPM
