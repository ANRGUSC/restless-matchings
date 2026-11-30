import Statements.RedrawRuntime

namespace RestlessMatchings.RedrawRuntime.Binary

abbrev Word := List Bool

/-- Little-endian digits. High zero digits are allowed. -/
def value : Word → ℕ
  | [] => 0
  | x::xs => x.toNat + 2*value xs

def addDigit (x y carry : Bool) : Bool × Bool :=
  (xor (xor x y) carry, (x && y) || (x && carry) || (y && carry))

/-- One column step of a ripple-carry adder. The counter charges one
fixed-size Boolean circuit and list-cell inspection per column. -/
def add : Word → Word → Bool → Word × ℕ
  | [], [], c => (if c then [true] else [], 1)
  | x::xs, [], c =>
    let d := addDigit x false c
    let s := add xs [] d.2
    (d.1::s.1,s.2+1)
  | [], y::ys, c =>
    let d := addDigit false y c
    let s := add [] ys d.2
    (d.1::s.1,s.2+1)
  | x::xs, y::ys, c =>
    let d := addDigit x y c
    let s := add xs ys d.2
    (d.1::s.1,s.2+1)

/-- Binary shift and add. The left operand supplies multiplier bits. -/
def mul : Word → Word → Word × ℕ
  | [], _ => ([],1)
  | x::xs, ys =>
    let s := mul xs ys
    if x then
      let t := add (false::s.1) ys false
      (t.1,s.2+t.2+1)
    else (false::s.1,s.2+1)

/-- Compare little-endian words with an incoming comparison of the less
significant digits. More significant unequal digits override it. -/
def leDigits : Word → Word → Bool → Bool × ℕ
  | [], [], c => (c,1)
  | x::xs, [], c =>
    let t := leDigits xs [] (if x then false else c)
    (t.1,t.2+1)
  | [], y::ys, c =>
    let t := leDigits [] ys (if y then true else c)
    (t.1,t.2+1)
  | x::xs, y::ys, c =>
    let t := leDigits xs ys (if x=y then c else y)
    (t.1,t.2+1)

/-- The first component counts visited ages and the second counts
constant-size digit/list operations. -/
def search (a b : Word) : ℕ → Word → Word → ℕ × ℕ
  | 0, _, _ => (0,1)
  | fuel+1, u, v =>
    let cmp := leDigits u v true
    if cmp.1 then (1,cmp.2+1) else
      let ua := mul a u
      let vb := mul b v
      let tail := search a b fuel ua.1 vb.1
      (tail.1+1,cmp.2+ua.2+vb.2+tail.2+1)

/-- The observed duration bounds the work, even if the supplied termination
cap is large. W covers initial operands, B both fixed multiplier widths. -/
def CutoffDigitCost : Prop :=
  ∀ (a b u v : Word) (fuel B W : ℕ),
    a.length ≤ B → b.length ≤ B → u.length ≤ W → v.length ≤ W →
    let result := search a b fuel u v
    result.1 = (cutoffLoop (value a) (value b) fuel (value u) (value v)).1 ∧
    result.2 ≤ 1+result.1 * (5+(2*B+3)*(W+2*B*(result.1+1)+4))

/-- A cutoff program for valid binary data. The two proof arguments are
input invariants and are erased on extraction. -/
abbrev CutoffProgram :=
  (a b t : Word) → value a < value b → 0 < value t → ℕ × ℕ

/-- A full invocation includes the first multiplication. Its search has
no caller-supplied cutoff or fuel. B and H denote the largest persistence
word width and the horizon word width, respectively. -/
def LearnerCutoffRuntime (run : CutoffProgram) : Prop :=
  ∀ (a b t : Word) (hab : value a < value b) (ht : 0 < value t),
    let ρ := (value a : ℝ) / value b
    let D := (run a b t hab ht).1
    let B := max a.length b.length
    let H := t.length
    D = (executableCutoff (value a) (value b) (value t)).1 ∧ 1 ≤ D ∧
    ρ^D ≤ 1/(value t : ℝ) ∧
    (∀ d : ℕ, 1 ≤ d → ρ^d ≤ 1/(value t : ℝ) → D ≤ d) ∧
    (D:ℝ) ≤ 1 + (1-ρ)⁻¹ * Real.log (value t) ∧
    (run a b t hab ht).2 ≤
      3+B*(H+2*B+3) + D*(5+(2*B+3)*(H+2*B+2*B*(D+1)+4))

end RestlessMatchings.RedrawRuntime.Binary
