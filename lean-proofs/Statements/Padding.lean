import Statements.Prediction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RestlessMatchings.Padding
noncomputable section

/-- The rewarding edge has states bad and good, with state reward zero or one.
The second edge is a zero-reward filler. Age is counted between actual plays. -/
def switch (good : Bool) (age : ℕ) : ℝ :=
  if good || decide (2 ≤ age) then 3/4 else 1/16

/-- Probability of a good observation on the next actual play, given the
probability of good at the previous play and the time between the plays. -/
def next (age : ℕ) (x : ℝ) : ℝ :=
  (1-x)*switch false age + x*(1-switch true age)

def goodProb (age : ℕ) (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | n+1 => next age (goodProb age initial n)

/-- With arbitrary real padding on K₁,₂, the only retained edge may be selected
both when scheduled and as its own filler. The comparator plays it every
other slot. At T=2n their respective limiting gains are 1/13 and 1/4. -/
def ActualPlayPaddingWitness : Prop :=
  (∀ s, Monotone (switch s)) ∧
  (∀ s age, 0 < switch s age ∧ switch s age < 1) ∧
  (∀ s age, 2 ≤ age → switch s age = switch s 2) ∧
  (∀ init : ℝ, 0 ≤ init → init ≤ 1 → ∀ n : ℕ,
    |(∑ t ∈ Finset.range (2*n), goodProb 1 init t) - (2*n:ℕ)/13| ≤ 2 ∧
    |(∑ t ∈ Finset.range n, goodProb 2 init t) - (2*n:ℕ)/4| ≤ 1) ∧
  (3 : ℝ) * (1/13) < 1/4

/-- Marginalizing a padded observation on an autonomous Markov channel
leaves all later observation expectations unchanged. -/
def IgnoredMarkovObservation : Prop :=
  ∀ {S : Type} (P : S → Prediction.Law S) (μ : Prediction.Law S) (a b : ℕ)
    (test : S → ℝ), (Prediction.predict P μ (a+b)).mean test =
    (Prediction.predict P μ a).mean (fun x => (Prediction.predict P (Prediction.Law.point x) b).mean test)

end
end RestlessMatchings.Padding
