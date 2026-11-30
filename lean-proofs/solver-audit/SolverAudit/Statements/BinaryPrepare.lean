import SolverAudit.Statements.BinaryLoop

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.RAM (Instr polyBound ratBits totalBits Trace scalarBound start State)
open Polynomial
noncomputable section

abbrev Input := ℕ × ℕ × List ℚ
def inputCode : Input → List Bool := prodCode unaryCode (prodCode unaryCode (listCode ratCode))

def clockPoly (c e : ℕ) : Polynomial ℕ := C c * (X+1)^e
def capacityPoly (p : List Instr) (c e : ℕ) : Polynomial ℕ :=
  C (programLiterals p+programAddressBound p+1) + X + clockPoly c e
def controlPoly (p : List Instr) (c e : ℕ) : Polynomial ℕ := C (programLiterals p) + clockPoly c e
def guardPoly (p : List Instr) (c e b l : ℕ) : Polynomial ℕ :=
  let n := capacityPoly p c e
  let w := clockPoly b l
  let h := controlPoly p c e
  2*n + 2*h + 2*(h+1) + 2*(1+n*(8*w+2)) + (1+n*(2*n+2)) + 4

@[simp] theorem clock_eval (c e n : ℕ) : (clockPoly c e).eval n = polyBound c e n := by
  simp [clockPoly,polyBound]

@[simp] theorem capacity_eval (p : List Instr) (c e n : ℕ) :
    (capacityPoly p c e).eval n=programLiterals p+programAddressBound p+1+n+polyBound c e n := by
  simp [capacityPoly]

@[simp] theorem guard_eval (p : List Instr) (c e b l n : ℕ) :
    (guardPoly p c e b l).eval n =
      frameBudget ((capacityPoly p c e).eval n) (polyBound b l n) (programLiterals p+polyBound c e n) := by
  simp [guardPoly,controlPoly,frameBudget]

private noncomputable def unaryPower : (e : ℕ) → P unaryCode unaryCode (fun n => n^e)
  | 0 => (Procedure.constant _ _ 1).congrFun (by simp)
  | e+1 => (Procedure.unaryMul.comp ((unaryPower e).pair (Procedure.identity _))).congrFun
      (by intro n; simp [pow_succ])

private theorem unaryPolynomial_exists (q : Polynomial ℕ) :
    Nonempty (P unaryCode unaryCode q.eval) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    exact ⟨(Procedure.unaryAdd.comp (hp.some.pair hq.some)).congrFun
      (by intro n; simp)⟩
  | monomial n a =>
    exact ⟨(Procedure.unaryMul.comp ((Procedure.constant _ _ a).pair (unaryPower n))).congrFun
      (by intro i; simp)⟩

/-- A uniform binary-stack program for evaluating a fixed nonnegative
    polynomial on a unary counter. -/
noncomputable def evalUnaryPolynomial (q : Polynomial ℕ) :
    P unaryCode unaryCode q.eval := (unaryPolynomial_exists q).some

private noncomputable def evalSize (q : Polynomial ℕ) :
    P inputCode unaryCode (fun x => q.eval (inputCode x).length) :=
  (evalUnaryPolynomial q).comp (Procedure.length.precompose inputCode)

private noncomputable def padTable {A : Type} (zero : A) (ea : A → List Bool)
    {cap : Input → ℕ} {data : Input → List A} (cp : P inputCode unaryCode cap)
    (xs : P inputCode (listCode ea) data) :
    P inputCode (listCode ea) (fun x => (List.range (cap x)).map (readTable zero (data x))) := by
  let ix := Procedure.first unaryCode inputCode
  let env := Procedure.second unaryCode inputCode
  exact (Procedure.tabulate (f := fun x j => readTable zero (data x) j) zero
    (read zero ix (xs.comp env))).comp (cp.pair (Procedure.identity _))

private noncomputable def initialFrame (p : List Instr) (c e : ℕ) :
    P inputCode frameCode (fun x => snapshot ((capacityPoly p c e).eval (inputCode x).length)
      (start [x.1,x.2.1] x.2.2)) := by
  let m := Procedure.first unaryCode (prodCode unaryCode (listCode ratCode))
  let tail := Procedure.second unaryCode (prodCode unaryCode (listCode ratCode))
  let d := (Procedure.first unaryCode (listCode ratCode)).comp tail
  let q := (Procedure.second unaryCode (listCode ratCode)).comp tail
  let ns := (Procedure.listCons unaryCode).comp (m.pair
    ((Procedure.listCons unaryCode).comp (d.pair (Procedure.constant inputCode (listCode unaryCode) []))))
  let cp := evalSize (capacityPoly p c e)
  let zero := Procedure.constant inputCode unaryCode 0
  exact (FrameCode.make cp zero zero (padTable 0 ratCode cp q) (padTable 0 unaryCode cp ns)).congrFun
    (by
      intro x
      have lookup {A : Type} (v : A) (xs : List A) :
          readTable v xs = fun i => xs[i]?.getD v := by
        funext i
        simp [readTable,List.headD_eq_head?_getD,List.head?_drop]
      simp [snapshot,start,lookup] <;> rfl)

def compute (p : List Instr) (c e b l : ℕ) (x : Input) : Frame :=
  let n := (inputCode x).length
  let initial := snapshot ((capacityPoly p c e).eval n) (start [x.1,x.2.1] x.2.2)
  ((guardedStep p)^[polyBound c e n] ((guardPoly p c e b l).eval n,initial)).2

/-- Polynomial-time preparation of both register banks, look-up bounds,
    and the unary execution clock, followed by the actual bit program. -/
noncomputable def compiled (p : List Instr) (c e b l : ℕ) :
    P inputCode frameCode (compute p c e b l) := by
  let input := (evalSize (clockPoly c e)).pair
    ((evalSize (guardPoly p c e b l)).pair (initialFrame p c e))
  exact ((Procedure.second unaryCode frameCode).comp ((guardedLoop p).comp input)).congrFun
    (by intro x; simp [compute,input])

end
end RestlessMatchings.NativeSolver.Binary
