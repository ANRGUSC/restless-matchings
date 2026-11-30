import SolverAudit.MatrixTape
import SolverAudit.BinaryPrepare
import OAI.Computability.QuantumFactoring.BitStackListFlatten

namespace RestlessMatchings.NativeSolver.Binary.FitMachine
open OAI.ExactQuantumFactoring.BitStackProgram

abbrev PairWords := List Bool × List Bool
abbrev Source := ℕ × SignedPair × SignedPair × List PairWords
def pairCode : PairWords → List Bool := prodCode id id
def paramsCode := prodCode signedPairCode (prodCode signedPairCode (listCode pairCode))
def srcCode : Source → List Bool := prodCode unaryCode paramsCode

def unsigned (neg : Bool) (p : PairWords) : SignedPair := (neg,p)
def zero : SignedPair := (false,[],[true])
def one : SignedPair := (false,[true],[true])
def minusOne : SignedPair := (true,[true],[true])
def minusTwo : SignedPair := (true,[false,true],[true])
def flip (v : SignedPair) : SignedPair := (!v.1,v.2)

abbrev Context := ℕ × ℕ × Source
def ctxCode : Context → List Bool := prodCode unaryCode (prodCode unaryCode srcCode)

inductive Address where
  | n | row | col | lit (k : ℕ)
  | add (a b : Address) | sub (a b : Address) | mul (a b : Address)
  | div (a b : Address) | mod (a b : Address)
deriving Inhabited
namespace Address
instance (n : ℕ) : OfNat Address n := ⟨.lit n⟩
instance : Add Address := ⟨.add⟩
instance : Sub Address := ⟨.sub⟩
instance : Mul Address := ⟨.mul⟩
instance : Div Address := ⟨.div⟩
instance : Mod Address := ⟨.mod⟩
def val (x : Context) : Address → ℕ
  | .n => x.2.2.1 | .row => x.1 | .col => x.2.1 | .lit k => k
  | .add a b => val x a + val x b | .sub a b => val x a - val x b
  | .mul a b => val x a * val x b | .div a b => val x a / val x b | .mod a b => val x a % val x b
noncomputable def program : (a : Address) → P ctxCode Nat.bits (fun x => val x a)
  | .row => Procedure.unaryToBits.comp (Procedure.first unaryCode (prodCode unaryCode srcCode))
  | .col => Procedure.unaryToBits.comp ((Procedure.first unaryCode srcCode).comp
      (Procedure.second unaryCode (prodCode unaryCode srcCode)))
  | .n => Procedure.unaryToBits.comp ((Procedure.first unaryCode paramsCode).comp
      ((Procedure.second unaryCode srcCode).comp (Procedure.second unaryCode (prodCode unaryCode srcCode))))
  | .lit k => Procedure.constant ctxCode Nat.bits k
  | .add a b => Procedure.binaryAdd.comp (a.program.pair b.program)
  | .sub a b => Procedure.binarySub.comp (a.program.pair b.program)
  | .mul a b => Procedure.binaryMul.comp (a.program.pair b.program)
  | .div a b => Procedure.binaryDiv.comp (a.program.pair b.program)
  | .mod a b => Procedure.binaryMod.comp (a.program.pair b.program)
end Address

inductive Check where
  | eq (a b : Address) | lt (a b : Address)
  | both (a b : Check) | either (a b : Check)
namespace Check
def val (x : Context) : Check → Bool
  | .eq a b => decide (a.val x = b.val x) | .lt a b => decide (a.val x < b.val x)
  | .both a b => val x a && val x b | .either a b => val x a || val x b
noncomputable def program : (v : Check) → P ctxCode Procedure.boolCode (fun x => val x v)
  | .lt a b => Procedure.binaryLt.comp (a.program.pair b.program)
  | .eq a b => (Procedure.boolNot.comp (Procedure.boolOr.comp
      ((Procedure.binaryLt.comp (a.program.pair b.program)).pair
       (Procedure.binaryLt.comp (b.program.pair a.program))))).congrFun (by
        intro x; apply Bool.eq_iff_iff.mpr; simp [val]; omega)
  | .both a b => Procedure.boolAnd.comp (a.program.pair b.program)
  | .either a b => Procedure.boolOr.comp (a.program.pair b.program)
end Check

inductive Cell where
  | const (a : SignedPair) | rho | negP0 | datum (neg : Bool) (index : Address)
  | select (p : Check) (y n : Cell)
namespace Cell
def val (x : Context) : Cell → SignedPair
  | .const v => v | .rho => x.2.2.2.1 | .negP0 => flip x.2.2.2.2.1
  | .datum b i => unsigned b (readTable ([],[]) x.2.2.2.2.2 (i.val x))
  | .select pred a b => if pred.val x then val x a else val x b
private noncomputable def params : P ctxCode paramsCode (fun x => x.2.2.2) :=
  (Procedure.second unaryCode paramsCode).comp ((Procedure.second unaryCode srcCode).comp
    (Procedure.second unaryCode (prodCode unaryCode srcCode)))
noncomputable def program : (c : Cell) → P ctxCode signedPairCode (fun x => val x c)
  | .const v => Procedure.constant _ _ v
  | .rho => (Procedure.first signedPairCode (prodCode signedPairCode (listCode pairCode))).comp params
  | .negP0 =>
    let p := (Procedure.first signedPairCode (listCode pairCode)).comp
      ((Procedure.second signedPairCode (prodCode signedPairCode (listCode pairCode))).comp params)
    ((Procedure.boolNot.comp ((Procedure.first Procedure.boolCode pairCode).comp p)).pair
      ((Procedure.second Procedure.boolCode pairCode).comp p))
  | .datum b j =>
    let dat := (Procedure.second signedPairCode (listCode pairCode)).comp
      ((Procedure.second signedPairCode (prodCode signedPairCode (listCode pairCode))).comp params)
    (Procedure.constant _ Procedure.boolCode b).pair ((Procedure.listGet pairCode ([],[])).comp (j.program.pair dat))
  | .select p y n => chooseIf p.program y.program n.program
end Cell

/-- The concrete design matrix uses the two distinguished columns, the
    state-weight block and the row-major block of absolute deviations. -/
def coefficient : Cell :=
  let s := Address.n
  let r := Address.row
  let c := Address.col
  let stateEnd := 4+2*s
  let vStart := 2+s
  let i := r-(4+s)
  let k := (r-stateEnd)%(s*s)
  let center := Check.either (.both (.eq c 0) (.eq (k/s) (k%s))) (.eq c (2+k%s))
  let dev := Check.eq c (vStart+k)
  let Z := Cell.const zero
  let pos := fun b => Cell.select b (.const one) Z
  let neg := fun b => Cell.select b (.const minusOne) Z
  .select (.lt r 4)
    (.select (.eq r 0) (neg (.eq c 0))
      (.select (.eq r 1) (pos (.eq c 0))
        (let sum := Check.either (.eq c 0) (.both (.lt 1 c) (.lt c vStart))
         .select (.eq r 2) (pos sum) (neg sum))))
    (.select (.lt r (4+s)) (neg (.eq c (2+(r-4))))
      (.select (.lt r stateEnd)
        (.select (.eq c 1) (.const minusTwo)
          (pos (.both (.lt (vStart+i*s-1) c) (.lt c (vStart+(i+1)*s)))))
        (.select (.lt r (stateEnd+s*s)) (neg center)
          (.select (.lt r (stateEnd+2*(s*s))) (.select center (.const one) (neg dev))
            (neg (.either center dev)))) ))

def rightHandSide : Cell :=
  let s := Address.n
  let r := Address.row
  let start := 4+2*s
  let k := (r-start)%(s*s)
  .select (.lt r 4) (.select (.eq r 1) .rho (.select (.eq r 2) (.const one)
    (.select (.eq r 3) (.const minusOne) (.const zero))))
    (.select (.lt r start) (.const zero) (.select (.lt r (start+s*s)) .negP0
      (.select (.lt r (start+2*(s*s))) (.datum false k) (.datum true k))))
def objective : Cell := .select (.eq .col 1) (.const minusOne) (.const zero)

def rows (s : ℕ) := 4+2*s+3*(s*s)
def cols (s : ℕ) := 2+s+s*s

def buildTape (x : Source) : List SignedPair :=
  let r := rows x.1
  let v := cols x.1
  ((List.range r).map (fun i => (List.range v).map (fun j => coefficient.val (i,j,x)))).flatten ++
    (List.range r).map (fun i => rightHandSide.val (i,0,x)) ++
    (List.range v).map (fun j => objective.val (0,j,x))

private noncomputable def rowSize : P srcCode unaryCode (fun x => rows x.1) :=
  ((evalUnaryPolynomial (4+2*Polynomial.X+3*(Polynomial.X*Polynomial.X))).comp
    (Procedure.first unaryCode paramsCode)).congrFun (by intro x; simp [rows])
private noncomputable def colSize : P srcCode unaryCode (fun x => cols x.1) :=
  ((evalUnaryPolynomial (2+Polynomial.X+Polynomial.X*Polynomial.X)).comp
    (Procedure.first unaryCode paramsCode)).congrFun (by intro x; simp [cols])

noncomputable def assemble : P srcCode (listCode signedPairCode) buildTape := by
  let rowEnv := prodCode unaryCode srcCode
  let j := Procedure.first unaryCode rowEnv
  let e := Procedure.second unaryCode rowEnv
  let i := Procedure.first unaryCode srcCode
  let x := Procedure.second unaryCode srcCode
  let flipCtx := (i.comp e).pair (j.pair (x.comp e))
  let matrixRow := (Procedure.tabulate (f:=fun (rs : ℕ × Source) k => coefficient.val (rs.1,k,rs.2))
    zero (coefficient.program.comp flipCtx)).comp ((colSize.comp x).pair (Procedure.identity rowEnv))
  let matrix := (Procedure.listFlatten signedPairCode zero).comp
    ((Procedure.tabulate (f:=fun (src : Source) r =>
      (List.range (cols src.1)).map (fun j => coefficient.val (r,j,src))) [] matrixRow).comp
      (rowSize.pair (Procedure.identity srcCode)))
  let z := Procedure.constant rowEnv unaryCode 0
  let rhs := (Procedure.tabulate (f:=fun (src : Source) r => rightHandSide.val (r,0,src))
    zero (rightHandSide.program.comp (i.pair (z.pair x)))).comp (rowSize.pair (Procedure.identity srcCode))
  let obj := (Procedure.tabulate (f:=fun (src : Source) j => objective.val (0,j,src))
    zero (objective.program.comp (z.pair (i.pair x)))).comp (colSize.pair (Procedure.identity srcCode))
  let append := Procedure.listAppend signedPairCode zero
  exact append.comp ((append.comp (matrix.pair rhs)).pair obj)

def rawRequest (x : Source) : RawInput := (rows x.1,cols x.1,buildTape x)
private noncomputable def request : P srcCode rawInputCode rawRequest :=
  rowSize.pair (colSize.pair assemble)

/-- Normalize the emitted unreduced pairs and execute the same fixed LP
    program that supplies the learned model. -/
noncomputable def execute (g : Engine) : P srcCode solutionCode (fun x =>
    g.result (rows x.1,cols x.1,(buildTape x).map normalizedValue)) := by
  let run : P srcCode solutionCode ((g.result ∘ normalizedInput) ∘ rawRequest) :=
    (rawSolver g).comp request
  exact run.congrFun (fun _ => rfl)

noncomputable def ticks (g : Engine) (x : Source) := ((execute g).runs x).choose
theorem ticks_spec (g : Engine) (x : Source) : ticks g x ≤ (execute g).bound.eval (srcCode x).length ∧
    Runs (execute g).program (singletonStore (execute g).input (srcCode x))
      (singletonStore (execute g).output (solutionCode (g.result (rows x.1,cols x.1,(buildTape x).map normalizedValue))))
      (ticks g x) := ((execute g).runs x).choose_spec

end RestlessMatchings.NativeSolver.Binary.FitMachine
