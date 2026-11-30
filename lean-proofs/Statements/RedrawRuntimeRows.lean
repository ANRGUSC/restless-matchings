import Statements.RedrawRuntimeBits

namespace RestlessMatchings.RedrawRuntime.Binary

/-- Sum the observed binary counts one column at a time. Each addition
uses the same checked ripple-carry routine as the cutoff. -/
def sumWords : List Word → Word × ℕ
  | [] => ([],1)
  | x::xs =>
    let tail := sumWords xs
    let total := add x tail.1 false
    (total.1,tail.2+total.2+1)

structure PreparedRow where
  uniform : Bool
  denominator : Word
  cost : ℕ

/-- Share the row denominator across all destinations. If there are no
observations the denominator is the number of states. -/
def prepareRow (states : Word) (counts : List Word) : PreparedRow :=
  let total := sumWords counts
  let zero := leDigits total.1 [] true
  ⟨zero.1,if zero.1 then states else total.1,total.2+zero.2+1⟩

def PreparedRow.numerator (row : PreparedRow) (count : Word) : Word :=
  if row.uniform then [true] else count

/-- Every emitted numerator/denominator pair denotes exactly the learner's
observed fitting-LP right-hand side, including unvisited origins. Runtime
starts with the counters accumulated during physical exploration. -/
def EmpiricalRowRuntime : Prop :=
  ∀ (s q : ℕ) [NeZero s] (initial : Fin s) (history : Estimation.Steps (Fin s) q)
    (i : Fin s) (counts : Fin s → Word) (states : Word) (w : ℕ),
    value states = s →
    (∀ j, value (counts j) = RedrawFit.count i j initial q history ∧ (counts j).length ≤ w) →
    let row := prepareRow states (List.ofFn counts)
    0 < value row.denominator ∧
    (∀ j, (value (row.numerator (counts j)) : ℚ)/value row.denominator =
      RedrawRegret.uniformEmpirical initial q history i j) ∧
    row.cost ≤ 3 + s*(w+s+3) + (w+s) ∧
    row.denominator.length ≤ max states.length (w+s)

end RestlessMatchings.RedrawRuntime.Binary
