import SolverAudit.Statements.FitRegisters
import SolverAudit.Statements.PriceMarshal
import Statements.RedrawRuntimeLabels

namespace RestlessMatchings.NativeSolver.Binary.InitialLabels
open OAI.ExactQuantumFactoring.BitStackProgram
open RedrawRuntime MainRegret RedrawRegret Planning BPM BPMRuntime Estimation Polynomial

/-- Width, channel count, two endpoint numbers, computed cover length, and
    the last received state. Raw binary input strings may have high zeroes. -/
abbrev Source := ℕ × List Bool × List Bool × List Bool × List Bool × List Bool
def restCode := prodCode id (prodCode id (prodCode id (prodCode id id)))
def code : Source → List Bool := prodCode unaryCode restCode
def naturalAge (r : Source) : ℕ :=
  let n := binaryValue r.2.1
  let block := ((n-binaryValue r.2.2.1)+binaryValue r.2.2.2.1)%n
  (n-1-block)*(binaryValue r.2.2.2.2.1+1)+1
def age (r : Source) := min (naturalAge r) (2^r.1-1)
def inputRow (r : Source) (key : MatchingCost.Edge) : SlotInput r.1 :=
  ⟨Word.ofNat r.1 (binaryValue r.2.2.2.2.2),Word.ofNat r.1 (age r),key⟩

private theorem unaryValue (w : ℕ) : binaryValue (unaryCode w)=2^w-1 := by
  have aux (k : ℕ) : binaryValue (unaryCode k)+1=2^k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change 1+2*binaryValue (unaryCode k)+1 = _
      rw [pow_succ,←ih]; omega
  have := aux w; omega

noncomputable def labelMachine : P code (prodCode id id) (fun r =>
    (wordCells (inputRow r ([],[])).id,wordCells (inputRow r ([],[])).age)) := by
  let w := Procedure.first unaryCode restCode
  let body := Procedure.second unaryCode restCode
  let n := Procedure.normalize.comp ((Procedure.first id (prodCode id (prodCode id (prodCode id id)))).comp body)
  let next := (Procedure.second id (prodCode id (prodCode id (prodCode id id)))).comp body
  let i := Procedure.normalize.comp ((Procedure.first id (prodCode id (prodCode id id))).comp next)
  let next := (Procedure.second id (prodCode id (prodCode id id))).comp next
  let j := Procedure.normalize.comp ((Procedure.first id (prodCode id id)).comp next)
  let next := (Procedure.second id (prodCode id id)).comp next
  let q := Procedure.normalize.comp ((Procedure.first id id).comp next)
  let state := Procedure.normalize.comp ((Procedure.second id id).comp next)
  let one := Procedure.constant code Nat.bits 1
  let sub := Procedure.binarySub.comp (n.pair i)
  let block := Procedure.binaryMod.comp ((Procedure.binaryAdd.comp (sub.pair j)).pair n)
  let delay := Procedure.binarySub.comp ((Procedure.binarySub.comp (n.pair one)).pair block)
  let visits := Procedure.binaryAdd.comp (q.pair one)
  let total := Procedure.binaryAdd.comp ((Procedure.binaryMul.comp (delay.pair visits)).pair one)
  let rawW := ((Procedure.identity (id : List Bool → List Bool)).precompose unaryCode).comp w
  let cap := Procedure.normalize.comp rawW
  let clipped := chooseIf (Procedure.binaryLt.comp (total.pair cap)) total cap
  have capped : P code Nat.bits age := clipped.congrFun (by
    intro r
    change (if decide (naturalAge r < binaryValue (unaryCode r.1)) then naturalAge r else binaryValue (unaryCode r.1)) = age r
    simp only [unaryValue,age,decide_eq_true_eq,min_def]; split_ifs <;> omega)
  exact (wordProgram.comp (w.pair state)).pair (wordProgram.comp (w.pair capped))

noncomputable def ticks (r : Source) := (labelMachine.runs r).choose

def saveLast : List Bool → List Bool × ℕ
  | [] => ([],1)
  | x::xs => let rest := saveLast xs; (x::rest.1,rest.2+2)

/-- Each observation replaces the previous state immediately. The new input
    crosses this register once, including the first observation of a block. -/
def retained {s : ℕ} (saved : List Bool) : (q : ℕ) → Steps (Fin s) q → List Bool
  | 0,_ => saved
  | q+1,(y,ys) => retained (saveLast y.val.bits).1 q ys

def source {m n q : ℕ} {s : MainRegret.Edge m n → ℕ} (w : ℕ) (cover : List Bool)
    (hist : Data (fun e => Fin (s e+1)) q) (e : MainRegret.Edge m n) : Source :=
  (w,n.bits,e.1.val.bits,e.2.val.bits,cover,retained (saveLast (hist e).1.val.bits).1 q (hist e).2)

noncomputable def inputBudget (width : Polynomial ℕ) : Polynomial ℕ :=
  2*width+8*(X+1)+2*(200*(10*(2*X+4)+1)^3)+8
noncomputable def initPolynomial (width : Polynomial ℕ) : Polynomial ℕ :=
  X*X*(labelMachine.bound.comp (inputBudget width)+2*width+5)+1

end RestlessMatchings.NativeSolver.Binary.InitialLabels
