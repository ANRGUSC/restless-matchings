import Statements.BPMRuntimeRows

namespace RestlessMatchings.Planning.BPMRuntime

/-- Little-endian fixed-width words. The programs below inspect individual
Boolean cells. No primitive operates on an unbounded integer. -/
inductive Word : ℕ → Type
  | nil : Word 0
  | cons {n : ℕ} : Bool → Word n → Word (n+1)

namespace Word

def value : {n : ℕ} → Word n → ℕ
  | _, nil => 0
  | _, cons b bs => b.toNat + 2*bs.value

def zero : (n : ℕ) → Word n
  | 0 => nil
  | n+1 => cons false (zero n)

/-- Full-adder ripple. Charge both input reads, five Boolean gates,
the output write and control flow by ten bit operations per column. -/
def ripple : {w : ℕ} → Word w → Word w → Bool → Word w × Bool × ℕ
  | _, nil, nil, c => (nil, c, 1)
  | _, cons a as, cons b bs, c =>
    let t := xor a b
    let (high, out, charge) := ripple as bs ((a && b) || (t && c))
    (cons (xor t c) high, out, charge+10)

def invert : {w : ℕ} → Word w → Word w
  | _, nil => nil
  | _, cons b bs => cons (!b) (invert bs)

/-- Shift-and-add, scanning a multiplier of any length. The accumulator
always has the multiplicand's width, including at intermediate steps. -/
def times : {v w : ℕ} → Word w → Word v → Word w × ℕ
  | _, w, _, nil => (zero w, 2*w+1)
  | _, _, x, cons b bs =>
    let (acc, prior) := times x bs
    let (twice, _, c₁) := ripple acc acc false
    if b then
      let (total, _, c₂) := ripple twice x false
      (total, prior+c₁+c₂+2)
    else (twice, prior+c₁+2)

def plus {w : ℕ} (x y : Word w) : Word w × ℕ :=
  let (out, _, cost) := ripple x y false
  (out,cost)

def minus {w : ℕ} (x y : Word w) : Word w × ℕ :=
  let (out, _, cost) := ripple x (invert y) true
  (out, cost + 3*w+1)

def isZero : {w : ℕ} → Word w → Bool × ℕ
  | _, nil => (true,1)
  | _, cons b bs =>
    let (rest,cost) := isZero bs
    (!b && rest,cost+3)

end Word

/-- The word programs compute the signed ring operations modulo 2^w
and zero detection; multiplications are charged quadratically and
all other operations linearly in the width. -/
def BinaryArithmetic : Prop :=
  ∀ (w : ℕ) (x y : Word w),
    (2^w : ℤ) ∣ ((x.plus y).1.value : ℤ) - ((x.value : ℤ)+y.value) ∧
    (2^w : ℤ) ∣ ((x.minus y).1.value : ℤ) - ((x.value : ℤ)-y.value) ∧
    (2^w : ℤ) ∣ ((x.times y).1.value : ℤ) - ((x.value : ℤ)*y.value) ∧
    (x.plus y).2 ≤ 10*w+1 ∧ (x.minus y).2 ≤ 13*w+2 ∧
    (x.times y).2 ≤ 2*w+1+w*(20*w+4) ∧
    ((x.isZero).1 = true ↔ x.value = 0) ∧ (x.isZero).2 = 3*w+1

end RestlessMatchings.Planning.BPMRuntime
