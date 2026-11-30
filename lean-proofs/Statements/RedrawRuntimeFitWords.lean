import Statements.RedrawRuntimeExecution

namespace RestlessMatchings.RedrawRuntime.Binary
open RedrawFit RedrawRegret Estimation

def emitRow (row : PreparedRow) : List Word → List (Word × Word) × ℕ
  | [] => ([],1)
  | x::xs =>
    let num := row.numerator x
    let den := row.denominator
    let tail := emitRow row xs
    ((num,den)::tail.1,tail.2+num.length+den.length+3)

/-- Emit and copy the raw rational fitting input once in row-major order. -/
def emitMatrix (states : Word) : List (List Word) → List (Word × Word) × ℕ
  | [] => ([],1)
  | xs::rest =>
    let row := prepareRow states xs
    let head := emitRow row xs
    let tail := emitMatrix states rest
    (head.1++tail.1,row.cost+head.2+tail.2+xs.length+2)

def emittedCell {s : ℕ} (cs : Fin s → Fin s → Word) (i j : Fin s) : Word × Word :=
  let row := prepareRow s.bits (List.ofFn (cs i))
  (row.numerator (cs i j),row.denominator)

def empiricalCopyBudget (s w : ℕ) :=
  1+s*(rowBudget s w + (1+s*(2*(w+s+1)+3))+s+2)

def EmpiricalWordMatrix : Prop :=
  ∀ (s n T : ℕ) [NeZero s], 0 < n →
    let q := (executableCover n T).1
    let w := 1+Nat.clog 2 (2*T)
    ∀ (x : Fin s) (ys : Steps (Fin s) q),
      let cs := fun i j => (count i j x q ys).bits
      let out := emitMatrix s.bits (List.ofFn fun i => List.ofFn (cs i))
      out.1 = (List.ofFn fun i => List.ofFn (emittedCell cs i)).flatten ∧
      out.2 ≤ empiricalCopyBudget s w ∧
      ∀ i j, let pair := emittedCell cs i j
        0 < value pair.2 ∧ (value pair.1 : ℚ)/value pair.2=uniformEmpirical x q ys i j ∧
        pair.1.length ≤ w+s+1 ∧ pair.2.length ≤ w+s+1

end RestlessMatchings.RedrawRuntime.Binary
