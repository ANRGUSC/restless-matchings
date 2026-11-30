import Statements.Padding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RestlessMatchings.Padding
noncomputable section

private theorem bounds (age : ℕ) (init : ℝ) (lo : 0 ≤ init) (hi : init ≤ 1) :
    ∀ t, 0 ≤ goodProb age init t ∧ goodProb age init t ≤ 1 := by
  intro t
  induction t with
  | zero => exact ⟨lo,hi⟩
  | succ t ih =>
    by_cases h : 2 ≤ age <;> simp [goodProb, next, switch, h] <;> constructor <;> linarith [ih.1,ih.2]

private theorem telescoping (age : ℕ) (init center slope : ℝ)
    (step : ∀ x, x-center = slope*(x-next age x)) (n : ℕ) :
    (∑ t ∈ Finset.range n, goodProb age init t) - n*center =
      slope*(init - goodProb age init n) := by
  induction n with
  | zero => simp [goodProb]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    change _ = slope*(init-next age (goodProb age init n))
    linarith only [ih,step (goodProb age init n)]

theorem actualPlayPaddingWitness : ActualPlayPaddingWitness := by
  refine ⟨?_,?_,?_,?_,by norm_num⟩
  · intro s i j h
    cases s <;> by_cases hi : 2 ≤ i <;> by_cases hj : 2 ≤ j <;>
      simp [switch,hi,hj] <;> first | omega | norm_num
  · intro s d
    cases s <;> by_cases h : 2 ≤ d <;> norm_num [switch,h]
  · intro s age h
    simp [switch,h]
  · intro init lo hi n
    have p := telescoping 1 init (1/13) (16/13) (by intro x; norm_num [next,switch]; ring) (2*n)
    have q := telescoping 2 init (1/2) (2/3) (by intro x; norm_num [next,switch]; ring) n
    obtain ⟨a,b⟩ := bounds 1 init lo hi (2*n)
    obtain ⟨c,d⟩ := bounds 2 init lo hi n
    push_cast at p ⊢
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith

#print axioms actualPlayPaddingWitness

theorem ignoredMarkovObservation : IgnoredMarkovObservation := by
  intro S P μ a b
  induction b with
  | zero => intro f; rfl
  | succ b ih =>
    intro f
    exact ih (fun x => (P x).mean f)

#print axioms ignoredMarkovObservation
end
end RestlessMatchings.Padding
