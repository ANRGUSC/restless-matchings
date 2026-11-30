import SolverAudit.Statements.FitObserved
import Statements.RedrawRuntimeEnvelope

namespace RestlessMatchings.NativeSolver.Binary.LearnerSizing
open OAI.ExactQuantumFactoring.BitStackProgram
open RedrawRuntime Polynomial

/-- Graph dimensions and the bounds on the largest state space and reward
    encoding, followed by the two model parameters and the binary horizon. -/
abbrev Source := (ℕ × ℕ × ℕ × ℕ) × (ℚ × ℚ) × ℕ
def dimsCode := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits))
def cutCode := prodCode (prodCode ratCode ratCode) Nat.bits
def sourceCode : Source → List Bool := prodCode dimsCode cutCode

def reciprocalCeil (ρ : ℚ) : ℕ := 1+(ρ.den-1)/(ρ.den-ρ.num.natAbs)

def scalarLength (q : ℚ) := 3+(q.num.natAbs.bits.length-1)+(q.den.bits.length-1)
def naturalSize (r : Source) :=
  r.1.1+r.1.2.1+r.1.2.2.1+r.1.2.2.2+scalarLength r.2.1.1+scalarLength r.2.1.2+
    reciprocalCeil r.2.1.1+(2*r.2.2-1).bits.length

private noncomputable def bitLength : P Nat.bits Nat.bits (fun n => n.bits.length) :=
  Procedure.unaryToBits.comp (Procedure.length.precompose Nat.bits)
private noncomputable def scalarMachine : P ratCode Nat.bits scalarLength := by
  let one := Procedure.constant ratCode Nat.bits 1
  let width := fun (f : ℚ → ℕ) (read : P ratCode Nat.bits f) =>
    Procedure.binarySub.comp ((bitLength.comp read).pair one)
  let num := width _ (Procedure.intAbs.comp Procedure.ratNum)
  let den := width _ Procedure.ratDen
  exact Procedure.binaryAdd.comp ((Procedure.binaryAdd.comp ((Procedure.constant ratCode Nat.bits 3).pair num)).pair den)
private noncomputable def ceilingMachine : P ratCode Nat.bits reciprocalCeil := by
  let one := Procedure.constant ratCode Nat.bits 1
  let den := Procedure.ratDen
  let num := Procedure.intAbs.comp Procedure.ratNum
  let gap := Procedure.binarySub.comp (den.pair num)
  let q := Procedure.binaryDiv.comp ((Procedure.binarySub.comp (den.pair one)).pair gap)
  exact Procedure.binaryAdd.comp (one.pair q)

noncomputable def dimensionMachine : P sourceCode Nat.bits naturalSize := by
  let ds := Procedure.first dimsCode cutCode
  let m := (Procedure.first Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits))).comp ds
  let e := (Procedure.second Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits))).comp ds
  let n := (Procedure.first Nat.bits (prodCode Nat.bits Nat.bits)).comp e
  let e := (Procedure.second Nat.bits (prodCode Nat.bits Nat.bits)).comp e
  let s := (Procedure.first Nat.bits Nat.bits).comp e
  let r := (Procedure.second Nat.bits Nat.bits).comp e
  let params := Procedure.second dimsCode cutCode
  let rat := (Procedure.first (prodCode ratCode ratCode) Nat.bits).comp params
  let ρ := (Procedure.first ratCode ratCode).comp rat
  let p := (Procedure.second ratCode ratCode).comp rat
  let t := (Procedure.second (prodCode ratCode ratCode) Nat.bits).comp params
  let a := Procedure.binaryAdd.comp (m.pair n)
  let a := Procedure.binaryAdd.comp (a.pair s)
  let a := Procedure.binaryAdd.comp (a.pair r)
  let a := Procedure.binaryAdd.comp (a.pair (scalarMachine.comp ρ))
  let a := Procedure.binaryAdd.comp (a.pair (scalarMachine.comp p))
  let a := Procedure.binaryAdd.comp (a.pair (ceilingMachine.comp ρ))
  let twice := Procedure.binaryMul.comp ((Procedure.constant sourceCode Nat.bits 2).pair t)
  let high := Procedure.binarySub.comp (twice.pair (Procedure.constant sourceCode Nat.bits 1))
  exact Procedure.binaryAdd.comp (a.pair (bitLength.comp high))

def appendCopy (tail : List Bool) : List Bool → List Bool × ℕ
  | [] => (tail,1)
  | b::bs => let r := appendCopy tail bs; (b::r.1,r.2+2)

/-- Decode the high bits first, copy the resulting unary block twice, and
    append the bit. Its time can grow with the numerical relaxation time. -/
def expand : List Bool → List Bool × ℕ
  | [] => ([],1)
  | b::bs =>
    let hi := expand bs
    let dbl := appendCopy hi.1 hi.1
    (if b then true::dbl.1 else dbl.1,hi.2+dbl.2+3)

def datum (m n S R T : ℕ) (ρ p₀ : ℚ) : Source := ((m,n,S,R),(ρ,p₀),T)

noncomputable def makeUnary (src : Source) :=
  let r := expand (naturalSize src).bits
  (r.1,(dimensionMachine.runs src).choose+r.2)

noncomputable def sizingCost : Polynomial ℕ :=
  dimensionMachine.bound.comp (20*(X+1)) + (X+1)*(3*X+6)

/-- A finite collection of fixed planner polynomials reads the shared size
    once and writes its layout widths and clocks in the specified order. -/
noncomputable def evaluateList : (ps : List (Polynomial ℕ)) → P unaryCode (listCode unaryCode)
    (fun x => ps.map (fun p => p.eval x))
  | [] => Procedure.constant _ _ []
  | p::ps => (Procedure.listCons unaryCode).comp ((evalUnaryPolynomial p).pair (evaluateList ps))

noncomputable def sizeListCost (ps : List (Polynomial ℕ)) := sizingCost+(evaluateList ps).bound

end RestlessMatchings.NativeSolver.Binary.LearnerSizing
