import SolverAudit.BinaryStep
import SolverAudit.Simulation

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.RAM (State scalarBound Trace start ratBits)

private theorem tableBits {A : Type} (code : A → List Bool) (xs : List A) (B : ℕ)
    (width : ∀ x ∈ xs, (code x).length ≤ B) :
    (listCode code xs).length ≤ 1+xs.length*(2*B+2) := by
  induction xs with
  | nil => simp [listCode]
  | cons a as ih =>
    have h := ih (fun x hx => width x (List.mem_cons_of_mem _ hx))
    have ha := width a (List.mem_cons_self)
    simp only [listCode_length_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def frameBudget (n B h : ℕ) :=
  2*n + 2*h + 2*(h+1) + 2*(1+n*(8*B+2)) + (1+n*(2*n+2)) + 4

private theorem snapshotBits {n B H : ℕ} {s : State ℚ}
    (width : scalarBound B s) (addr : ∀ j, s.index j ≤ n)
    (pc : s.pc ≤ H) (tag : s.output.elim 0 (fun j => j+1) ≤ H+1) :
    (frameCode (snapshot n s)).length ≤ frameBudget n B H := by
  have hq := tableBits ratCode ((List.range n).map s.data) (4*B) (by
    intro q h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact (rationalCode_length _).trans (Nat.mul_le_mul_left _ (width i)))
  have ha := tableBits unaryCode ((List.range n).map s.index) n (by
    intro q h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simpa [unaryCode] using addr i)
  simp only [List.length_map,List.length_range] at hq ha
  rw [show 2*(4*B)+2=8*B+2 by omega] at hq
  simp only [frameCode,snapshot,prodCode,pairBits_length,unaryCode,List.length_replicate,frameBudget]
  omega

/-- The guard bounds the size of every representation on arbitrary inputs
    for the generic polynomial-time iterator. The solver trace stays inside
    it throughout. -/
abbrev Guarded := ℕ × Frame
def guardedCode : Guarded → List Bool := prodCode unaryCode frameCode
def guardedStep (p : List OAI.Optimization.LinearProgramming.RAM.Instr) (x : Guarded) : Guarded :=
  let next := Frame.step p x.2
  if (frameCode next).length ≤ x.1 then (x.1,next) else x

private noncomputable def guardedProgram (p : List OAI.Optimization.LinearProgramming.RAM.Instr) :
    P guardedCode guardedCode (guardedStep p) := by
  let limit := Procedure.first unaryCode frameCode
  let frame := Procedure.second unaryCode frameCode
  let next := (FrameCode.step p).comp frame
  let length := (Procedure.length.precompose frameCode).comp next
  let check := Procedure.unaryLe.comp (length.pair limit)
  exact (chooseIf check (limit.pair next) (Procedure.identity _)).congrFun (by
    intro x; simp [guardedStep,check,length,next,limit,frame,Function.comp_apply])

private theorem boundedIteration (p : List OAI.Optimization.LinearProgramming.RAM.Instr)
    (x : Guarded) (i : ℕ) :
    ((guardedStep p)^[i] x).1=x.1 ∧
    (frameCode ((guardedStep p)^[i] x).2).length ≤ max (frameCode x.2).length x.1 := by
  induction i with
  | zero => exact ⟨rfl,le_max_left _ _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    let y := (guardedStep p)^[i] x
    change (guardedStep p y).1 = x.1 ∧ _ ≤ _
    by_cases h : (frameCode (Frame.step p y.2)).length ≤ y.1
    · simpa [guardedStep,h,y] using
        And.intro ih.1 ((h.trans_eq ih.1).trans (le_max_right (frameCode x.2).length x.1))
    · simpa [guardedStep,h,y] using ih

noncomputable def guardedLoop (p : List OAI.Optimization.LinearProgramming.RAM.Instr) :
    P (prodCode unaryCode guardedCode) guardedCode (fun x => (guardedStep p)^[x.1] x.2) :=
  (guardedProgram p).iterate (Polynomial.C 4*(Polynomial.X+1)) (by
    intro n x i hi
    obtain ⟨h₁,h₂⟩ := boundedIteration p x i
    simp only [guardedCode,prodCode,pairBits_length,unaryCode,List.length_replicate,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,h₁]
    omega)

private theorem frozen (p : List OAI.Optimization.LinearProgramming.RAM.Instr)
    {f : Frame} (hf : f.tag ≠ 0) : Frame.step p f = f := by simp [Frame.step,hf]

theorem guardedTrace {p : List OAI.Optimization.LinearProgramming.RAM.Instr}
    {m d k B : ℕ} {input : List ℚ} {t : Fin (k+1) → State ℚ}
    (run : Trace p (start [m,d] input) k t) (width : ∀ i, scalarBound B (t i))
    {n H : ℕ} (lit : programLiterals p<n) (adr : programAddressBound p+m+d+k<n)
    (ctr : programLiterals p+k ≤ H) {g : ℕ} (guard : frameBudget n B H ≤ g) :
    ∀ i : Fin (k+1),
      (guardedStep p)^[i.val] (g,snapshot n (start [m,d] input)) = (g,snapshot n (t i)) := by
  intro i
  induction i using Fin.induction with
  | zero => simp [run.1]
  | succ i ih =>
    simp only [Fin.val_castSucc] at ih
    change (guardedStep p)^[i.val+1] _=_
    rw [Function.iterate_succ_apply',ih]
    have hs := traceSnapshots run lit adr i.succ
    have hprev := traceSnapshots run lit adr i.castSucc
    simp only [Fin.val_castSucc] at hprev
    change (Frame.step p)^[i.val+1] _=_ at hs
    rw [Function.iterate_succ_apply',hprev] at hs
    have hc := traceControl run i.succ
    have hi := i.isLt
    have sz := snapshotBits (n:=n) (H:=H) (width i.succ) (by
      intro j; have := addressBound run i.succ j; simp only [Fin.val_succ] at this; omega)
      (by simp only [Fin.val_succ] at hc; omega) (by omega)
    simp [guardedStep,hs,sz.trans guard]

theorem finishEarly {p : List OAI.Optimization.LinearProgramming.RAM.Instr}
    {f : Frame} {g : ℕ} (hf : f.tag ≠ 0) (extra : ℕ) :
    (guardedStep p)^[extra] (g,f) = (g,f) := by
  have fixed : guardedStep p (g,f)=(g,f) := by simp [guardedStep,frozen p hf]
  induction extra with
  | zero => rfl
  | succ i hi => rw [Function.iterate_succ_apply',hi,fixed]

end RestlessMatchings.NativeSolver.Binary
