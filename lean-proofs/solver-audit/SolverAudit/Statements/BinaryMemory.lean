import SolverAudit.Statements.BinaryArithmetic
import SolverAudit.Statements.Machine
import OAI.Computability.QuantumFactoring.BitStackListIndex
import OAI.Computability.QuantumFactoring.BitStackTabulate
import OAI.Computability.QuantumFactoring.BitStackUnary

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram

variable {X A : Type} {ex : X → List Bool} {ea : A → List Bool}

abbrev P (ex : X → List Bool) (ea : A → List Bool) (f : X → A) := Procedure ex ea f

noncomputable def chooseIf {b : X → Bool} {f g : X → A}
    (condition : P ex Procedure.boolCode b) (yes : P ex ea f) (no : P ex ea g) :
    P ex ea (fun x => if b x then f x else g x) :=
  (Procedure.choose no yes).comp (condition.pair (Procedure.identity ex))

noncomputable def eqUnary {a b : X → ℕ} (pa : P ex unaryCode a) (pb : P ex unaryCode b) :
    P ex Procedure.boolCode (fun x => decide (a x = b x)) :=
  (Procedure.boolAnd.comp ((Procedure.unaryLe.comp (pa.pair pb)).pair
    (Procedure.unaryLe.comp (pb.pair pa)))).congrFun (by
      intro x
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      omega)

noncomputable def read {idx : X → ℕ} {table : X → List A} (zero : A)
    (j : P ex unaryCode idx) (t : P ex (listCode ea) table) :
    P ex ea (fun x => readTable zero (table x) (idx x)) :=
  (Procedure.listGet ea zero).comp ((Procedure.unaryToBits.comp j).pair t)

/-- Numbering cells and copying the new memory image is an actual Boolean
    stack computation. Its polynomial accounts for both sequential access
    to the old table and serialization of the updated values. -/
noncomputable def write {cap dst : X → ℕ} {value : X → A} {table : X → List A}
    (zero : A) (capacity : P ex unaryCode cap) (address : P ex unaryCode dst)
    (newValue : P ex ea value) (memory : P ex (listCode ea) table) :
    P ex (listCode ea) (fun x => writeTable zero (cap x) (dst x) (value x) (table x)) := by
  let ix := Procedure.first unaryCode ex
  let env := Procedure.second unaryCode ex
  let select := chooseIf (eqUnary ix (address.comp env)) (newValue.comp env)
    (read zero ix (memory.comp env))
  let cell : P (prodCode unaryCode ex) ea (fun x =>
    if x.1=dst x.2 then value x.2 else readTable zero (table x.2) x.1) :=
    select.congrFun (by intro x; simp [select, ix, env, Function.comp_apply])
  exact (Procedure.tabulate (f := fun x j =>
    if j=dst x then value x else readTable zero (table x) j) zero cell).comp
    (capacity.pair (Procedure.identity ex))

/-- All address values have polynomial numerical magnitude. Unary encoding
    therefore suffices for the capacity, program counter and address bank. -/
def frameCode : Frame → List Bool :=
  prodCode unaryCode (prodCode unaryCode (prodCode unaryCode
    (prodCode (listCode ratCode) (listCode unaryCode))))

namespace FrameCode
def bank := prodCode (listCode ratCode) (listCode unaryCode)
def control := prodCode unaryCode bank
def state := prodCode unaryCode control
noncomputable def cap : P frameCode unaryCode Frame.cap := Procedure.first _ _
noncomputable def rest : P frameCode state (fun f => f.2) := Procedure.second _ _
noncomputable def pc : P frameCode unaryCode Frame.pc := (Procedure.first _ _).comp rest
noncomputable def body : P frameCode control (fun f => f.2.2) := (Procedure.second _ _).comp rest
noncomputable def tag : P frameCode unaryCode Frame.tag := (Procedure.first _ _).comp body
noncomputable def banks : P frameCode bank (fun f => f.2.2.2) := (Procedure.second _ _).comp body
noncomputable def values : P frameCode (listCode ratCode) Frame.values :=
  (Procedure.first _ _).comp banks
noncomputable def indices : P frameCode (listCode unaryCode) Frame.indices :=
  (Procedure.second _ _).comp banks
noncomputable def make {ca pc tag : X → ℕ} {q : X → List ℚ} {a : X → List ℕ}
    (cp : P ex unaryCode ca) (pp : P ex unaryCode pc) (tp : P ex unaryCode tag)
    (qp : P ex (listCode ratCode) q) (ap : P ex (listCode unaryCode) a) :
    P ex frameCode (fun x => (ca x,pc x,tag x,q x,a x)) :=
  cp.pair (pp.pair (tp.pair (qp.pair ap)))

noncomputable def literal (n : ℕ) : P frameCode unaryCode (fun _ => n) :=
  Procedure.constant _ _ n
noncomputable def data {ix : Frame → ℕ} (i : P frameCode unaryCode ix) :
    P frameCode ratCode (fun f => f.data (ix f)) := read 0 i values
noncomputable def index {ix : Frame → ℕ} (i : P frameCode unaryCode ix) :
    P frameCode unaryCode (fun f => f.index (ix f)) := read 0 i indices
end FrameCode

end RestlessMatchings.NativeSolver.Binary
