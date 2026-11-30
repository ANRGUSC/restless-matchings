import SolverAudit.BinaryStep
import SolverAudit.Simulation
import SolverAudit.Statements.BinaryLoop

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
