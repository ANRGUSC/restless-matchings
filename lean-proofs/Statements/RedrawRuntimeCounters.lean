import Statements.RedrawRuntimeBits
import Statements.CoverSearch
import Mathlib.Data.Nat.Size

namespace RestlessMatchings.RedrawRuntime.Binary
open RedrawFit RedrawRegret Estimation

/-- Increment a canonical little-endian word, stopping when carry clears. -/
def increment : Word → Word × ℕ
  | [] => ([true],1)
  | false::xs => (true::xs,1)
  | true::xs => let next := increment xs; (false::next.1,next.2+1)

def sameWord : Word → Word → Bool × ℕ
  | [],[] => (true,1)
  | x::xs,y::ys =>
    if x=y then let r := sameWord xs ys; (r.1,r.2+1) else (false,1)
  | _,_ => (false,1)

structure CounterCell where
  origin : Word
  dest : Word
  tally : Word
deriving DecidableEq

def keys (s : ℕ) : List (Fin s × Fin s) :=
  (List.ofFn fun i : Fin s => List.ofFn fun j : Fin s => (i,j)).flatten

def countTable {s : ℕ} (counts : Fin s → Fin s → ℕ) : List CounterCell :=
  (keys s).map (fun (i,j) => ⟨i.val.bits,j.val.bits,(counts i j).bits⟩)

/-- Inspect the finite dense tape for one designated transition. Charge
the comparisons, the increment and a full copy of each retained record. -/
def observe (x y : Word) : List CounterCell → List CounterCell × ℕ
  | [] => ([],1)
  | c::cs =>
    let left := sameWord x c.origin
    let right := sameWord y c.dest
    let next := if left.1 && right.1 then increment c.tally else (c.tally,1)
    let rest := observe x y cs
    ({c with tally := next.1}::rest.1,rest.2+left.2+right.2+next.2+
      c.origin.length+c.dest.length+next.1.length+4)

def observePath {s : ℕ} (table : List CounterCell) (x : Fin s) :
    (q : ℕ) → Steps (Fin s) q → List CounterCell
  | 0,_ => table
  | q+1,(y,ys) => observePath (observe x.val.bits y.val.bits table).1 y q ys

/-- After a forward stream of observations the retained table contains
the exact canonical binary counts, including zero cells. The cost of an
individual new transition uses only the logarithm of the horizon. -/
def OnlineCountUpdates : Prop :=
  (∀ (s q : ℕ) (x : Fin s) (ys : Steps (Fin s) q),
    observePath (countTable (fun _ _ : Fin s => 0)) x q ys =
      countTable (fun i j => count i j x q ys)) ∧
  (∀ (s n T : ℕ), 0 < n → ∀ (x y : Fin s) (c : Fin s → Fin s → ℕ),
    (∀ i j, c i j ≤ (executableCover n T).1) →
    let out := observe x.val.bits y.val.bits (countTable c)
    out.1 = countTable (fun i j => c i j + if x=i ∧ y=j then 1 else 0) ∧
    out.2 ≤ 1+s^2*(4*s+2*(1+Nat.clog 2 (2*T))+9))

end RestlessMatchings.RedrawRuntime.Binary
