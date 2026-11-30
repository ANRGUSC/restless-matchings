import SolverAudit.PolicyEngine
import Statements.BPMRuntimeExtraction

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram Planning.BPMRuntime

/-- Little-endian cells on the graph algorithm's fixed-width tape. -/
def wordCells {w : ℕ} : Word w → List Bool
  | .nil => []
  | .cons b bs => b :: wordCells bs

private def padded : ℕ → List Bool → List Bool
  | 0,_ => []
  | w+1,s => s.headD false :: padded w s.tail

private theorem padded_length (w : ℕ) (s : List Bool) : (padded w s).length = w := by
  induction w generalizing s with
  | zero => rfl
  | succ w ih => simp [padded,ih]

private theorem padded_eq (w : ℕ) (s : List Bool) :
    padded w s = wordCells (Word.ofNat w (binaryValue s)) := by
  induction w generalizing s with
  | zero => rfl
  | succ w ih =>
    rw [padded,Word.ofNat,wordCells,ih]
    have h := binaryValue_head_tail s
    have hb (b : Bool) (n : ℕ) : b = decide ((b.toNat+2*n)%2=1) := by
      cases b <;> simp [Nat.add_mod]
    have ht (b : Bool) (n : ℕ) : n=(b.toNat+2*n)/2 := by
      cases b <;> simp <;> omega
    have head : s.headD false = decide (binaryValue s%2=1) := by
      rw [h]
      exact hb _ _
    have tail : binaryValue s.tail = binaryValue s/2 := by
      rw [h]
      exact ht _ _
    rw [head,tail]

private abbrev Buffer := List Bool × List Bool
private def bufferCode : Buffer → List Bool := prodCode id id
private def shift (s : Buffer) : Buffer := (s.1.tail,s.1.headD false :: s.2)
private theorem shift_iterate (i : ℕ) (s : Buffer) :
    (shift^[i] s).2 = (padded i s.1).reverse ++ s.2 ∧
      (shift^[i] s).1.length ≤ s.1.length := by
  induction i generalizing s with
  | zero => simp [padded]
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨out,len⟩ := ih (shift s)
    refine ⟨?_,len.trans ?_⟩
    · simpa [padded,shift,List.append_assoc] using out
    · simp [shift]

/-- Convert a canonical binary integer to exactly w physical word cells,
    truncating high bits and padding missing bits with zeros. -/
noncomputable def wordProgram : P (prodCode unaryCode Nat.bits) id
    (fun x => wordCells (Word.ofNat x.1 x.2)) := by
  let inp := Procedure.first (id : List Bool → List Bool) id
  let acc := Procedure.second (id : List Bool → List Bool) id
  let step : P bufferCode bufferCode shift := (Procedure.tail.comp inp).pair
    (Procedure.cons.comp ((Procedure.head.comp inp).pair acc))
  let loop := step.iterate (Polynomial.X+1) (by
    intro n s i hi
    obtain ⟨out,len⟩ := shift_iterate i s
    simp only [bufferCode,prodCode,pairBits_length,id_eq,Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_one,out,List.length_append,List.length_reverse,padded_length]
    omega)
  let w := Procedure.first unaryCode Nat.bits
  let data := (Procedure.identity (id : List Bool → List Bool)).precompose Nat.bits
  let raw := data.comp (Procedure.second unaryCode Nat.bits)
  let initial := w.pair (raw.pair (Procedure.constant _ (id : List Bool → List Bool) []))
  exact (Procedure.reverse.comp (acc.comp (loop.comp initial))).congrFun (by
    intro x
    change (shift^[x.1] (x.2.bits,[])).2.reverse = _
    rw [(shift_iterate ..).1]
    simp [padded_eq,binaryValue_bits])

abbrev WordRequest := ℕ × ℕ × Input
def wordRequestCode : WordRequest → List Bool := prodCode unaryCode (prodCode unaryCode inputCode)
def wordResultCode : List Bool × List Bool → List Bool := prodCode id id
noncomputable def selected (g : Engine) (x : WordRequest) : ℚ :=
  readTable 0 (g.result x.2.2).1 x.2.1
noncomputable def asWords (g : Engine) (x : WordRequest) : List Bool × List Bool :=
  (wordCells (Word.ofNat x.1 (selected g x).num.natAbs),wordCells (Word.ofNat x.1 (selected g x).den))

/-- Run the fixed solver, select the primal coordinate and serialize both
    nonnegative price components in the planner's word encoding. -/
noncomputable def wordOracle (g : Engine) : P wordRequestCode wordResultCode (asWords g) := by
  let w := Procedure.first unaryCode (prodCode unaryCode inputCode)
  let tail := Procedure.second unaryCode (prodCode unaryCode inputCode)
  let ix := (Procedure.first unaryCode inputCode).comp tail
  let raw := (Procedure.second unaryCode inputCode).comp tail
  let vals := (Procedure.first (listCode ratCode) (listCode ratCode)).comp (g.machine.comp raw)
  let scalar := read 0 ix vals
  let format := (wordProgram.comp ((Procedure.first unaryCode ratCode).pair
    ((Procedure.intAbs.comp Procedure.ratNum).comp (Procedure.second unaryCode ratCode)))).pair
    (wordProgram.comp ((Procedure.first unaryCode ratCode).pair
      (Procedure.ratDen.comp (Procedure.second unaryCode ratCode))))
  exact format.comp (w.pair scalar)

/-- Measured charge of the concrete bit program, including writing both
    fixed-width results. -/
noncomputable def wordTicks (g : Engine) (x : WordRequest) := ((wordOracle g).runs x).choose
theorem wordTicks_spec (g : Engine) (x : WordRequest) :
    wordTicks g x ≤ (wordOracle g).bound.eval (wordRequestCode x).length ∧
    Runs (wordOracle g).program (singletonStore (wordOracle g).input (wordRequestCode x))
      (singletonStore (wordOracle g).output (wordResultCode (asWords g x))) (wordTicks g x) :=
  ((wordOracle g).runs x).choose_spec

theorem wordRequest_width (w i m d : ℕ) (input : List ℚ) :
    (wordRequestCode (w,i,m,d,input)).length ≤
      16*(w+i+m+d+OAI.Optimization.LinearProgramming.RAM.totalBits input+1) := by
  have := (inputWidths m d input).2.2
  simp only [wordRequestCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
  omega

noncomputable def wordClock (g : Engine) : Polynomial ℕ :=
  (wordOracle g).bound.comp (Polynomial.C 16*(Polynomial.X+1))

theorem wordTicks_le (g : Engine) (w i m d : ℕ) (input : List ℚ) :
    wordTicks g (w,i,m,d,input) ≤
      (wordClock g).eval (w+i+m+d+OAI.Optimization.LinearProgramming.RAM.totalBits input) := by
  apply (wordTicks_spec g _).1.trans
  simpa [wordClock,Polynomial.eval_comp] using
    (Procedure.eval_nat_mono (p:=(wordOracle g).bound) (wordRequest_width w i m d input))

#print axioms wordTicks_spec
end RestlessMatchings.NativeSolver.Binary
