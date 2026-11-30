import SolverAudit.Machine

namespace RestlessMatchings.NativeSolver.Binary
open OAI.Optimization.LinearProgramming.RAM

/-- One fixed number dominates all literal registers, targets, and tags in
    the source instruction. -/
def instructionSize : Instr → ℕ
  | .const d _ => d
  | .copy d a | .load d a | .store d a | .addrConst d a | .addrCopy d a
  | .incr d a | .decr d a | .addrLoad d a | .addrStore d a => d+a
  | .add d a b | .sub d a b | .mul d a b | .div d a b => d+a+b
  | .branchLT a b y n | .branchAddrLT a b y n => a+b+y+n
  | .jump n | .halt n => n

def programLiterals : Program → ℕ
  | [] => 0
  | i::p => max (instructionSize i) (programLiterals p)

private theorem instruction_le {p : Program} {i : Instr} (h : i ∈ p) :
    instructionSize i ≤ programLiterals p := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

def snapshot (n : ℕ) (s : State ℚ) : Frame :=
  (n,s.pc,s.output.elim 0 (fun t => t+1),(List.range n).map s.data,(List.range n).map s.index)

private theorem read_snapshot {A : Type} {n j : ℕ} (zero : A) (f : ℕ → A) (hj : j<n) :
    readTable zero ((List.range n).map f) j = f j := by
  simp only [readTable,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp

private theorem write_snapshot {A : Type} (zero x : A) (n dst : ℕ) (f : ℕ → A) :
    writeTable zero n dst x ((List.range n).map f) = (List.range n).map (Function.update f dst x) := by
  unfold writeTable
  apply List.map_congr_left
  intro j hj
  rw [read_snapshot zero f (List.mem_range.mp hj)]
  by_cases h : j=dst <;> simp [Function.update,h]

theorem snapData {n j : ℕ} (s : State ℚ) (h : j<n) :
    (snapshot n s).data j = s.data j := read_snapshot 0 s.data h
@[simp] private theorem snapIndex {n j : ℕ} (s : State ℚ) (h : j<n) :
    (snapshot n s).index j = s.index j := read_snapshot 0 s.index h

private theorem snapWriteQ (n : ℕ) (s : State ℚ) (d : ℕ) (v : ℚ) :
    (snapshot n s).putData d v = snapshot n (s.putData d v) := by
  simp only [snapshot,Frame.putData,Frame.cap,Frame.pc,Frame.tag,Frame.values,Frame.indices,
    State.putData,write_snapshot] <;> rfl
private theorem snapWriteN (n : ℕ) (s : State ℚ) (d v : ℕ) :
    (snapshot n s).putIndex d v = snapshot n (s.putIndex d v) := by
  simp only [snapshot,Frame.putIndex,Frame.cap,Frame.pc,Frame.tag,Frame.values,Frame.indices,
    State.putIndex,write_snapshot] <;> rfl

private theorem literalExec (n : ℕ) {s t : State ℚ} (i : Instr) (lit : instructionSize i < n)
    (indices : ∀ j, s.index j < n) (run : execInstr i s = some t) :
    Frame.execute i (snapshot n s) = snapshot n t := by
  cases i <;> simp only [instructionSize] at lit <;> simp only [execInstr,Option.some.injEq] at run
  case div d a b =>
    split at run
    · contradiction
    · injection run with eq; subst t
      simp only [Frame.execute,snapData s (show a<n by omega),snapData s (show b<n by omega),snapWriteQ]
  all_goals subst t
  all_goals simp (disch := first | apply indices | omega) only
    [Frame.execute,snapData,snapIndex,snapWriteQ,snapWriteN]
  all_goals rfl

private theorem dispatch_at (f : Frame) (p : List Instr) (base j : ℕ) {i : Instr}
    (hpc : f.pc=base+j) (hi : p[j]?=some i) : Frame.dispatch p base f = Frame.execute i f := by
  induction p generalizing base j with
  | nil => simp at hi
  | cons a p ih =>
    cases j with
    | zero =>
      simp at hi
      subst i
      simp [Frame.dispatch,hpc]
    | succ j =>
      have hne : f.pc ≠ base := by omega
      simp only [Frame.dispatch,if_neg hne]
      apply ih (base+1) j (by omega)
      simpa using hi

private theorem oneStep {p : Program} {s t : State ℚ} {n : ℕ} (lit : programLiterals p < n)
    (indices : ∀ j, s.index j < n) (run : step p s = some t) :
    Frame.step p (snapshot n s) = snapshot n t := by
  cases htag : s.output with
  | some tag => simp [step,htag] at run
  | none =>
    cases hi : p[s.pc]? with
    | none => simp [step,htag,hi] at run
    | some i =>
      have h := literalExec n i ((instruction_le (List.mem_of_getElem? hi)).trans_lt lit)
        indices (by simpa [step,htag,hi] using run)
      have pc : (snapshot n s).pc=0+s.pc := (Nat.zero_add _).symm
      simpa only [Frame.step,show (snapshot n s).tag=0 by simp [snapshot,Frame.tag,htag],
        if_true,dispatch_at (snapshot n s) p 0 s.pc pc hi] using h

private def tagCode (s : State ℚ) := s.output.elim 0 (fun j => j+1)

private theorem controlInstr {s t : State ℚ} {i : Instr} {L j : ℕ}
    (lit : instructionSize i ≤ L) (pc : s.pc ≤ L+j) (tag : tagCode s ≤ L+1)
    (run : execInstr i s = some t) : t.pc ≤ L+(j+1) ∧ tagCode t ≤ L+1 := by
  cases i <;> simp only [instructionSize] at lit <;> simp only [execInstr,Option.some.injEq] at run
  case div =>
    split at run
    · contradiction
    · injection run with eq; subst t
      exact ⟨by change s.pc+1 ≤ L+(j+1); omega, tag⟩
  all_goals subst t
  all_goals simp only [State.putData,State.putIndex,tagCode,Option.elim_some] at tag ⊢
  all_goals first | omega | (split <;> omega)

theorem traceControl {p : Program} {m d k : ℕ} {input : List ℚ}
    {t : Fin (k+1) → State ℚ} (run : Trace p (start [m,d] input) k t) (i : Fin (k+1)) :
    (t i).pc ≤ programLiterals p+i.val ∧
      (t i).output.elim 0 (fun j => j+1) ≤ programLiterals p+1 := by
  induction i using Fin.induction with
  | zero => simp [run.1,start]
  | succ i ih =>
    have h := run.2 i
    cases ho : (t i.castSucc).output with
    | some v => simp [step,ho] at h
    | none =>
      cases hi : p[(t i.castSucc).pc]? with
      | none => simp [step,ho,hi] at h
      | some op =>
        exact controlInstr (instruction_le (List.mem_of_getElem? hi)) ih.1 ih.2
          (by simpa [step,ho,hi] using h)

/-- The Boolean interpreter's high-level state after each step is exactly
    the prefix of the source RAM demanded by the finite table capacity. -/
theorem traceSnapshots {p : Program} {m d k : ℕ} {input : List ℚ}
    {t : Fin (k+1) → State ℚ} (run : Trace p (start [m,d] input) k t)
    {n : ℕ} (lit : programLiterals p < n) (size : programAddressBound p + m + d + k < n) :
    ∀ i : Fin (k+1), (Frame.step p)^[i.val] (snapshot n (start [m,d] input)) = snapshot n (t i) := by
  intro i
  induction i using Fin.induction with
  | zero => simp [run.1]
  | succ i ih =>
    change (Frame.step p)^[i.val+1] _ = _
    simp only [Fin.val_castSucc] at ih
    rw [Function.iterate_succ_apply',ih]
    apply oneStep lit _ (run.2 i)
    intro j
    have hj := addressBound run i.castSucc j
    have hi := i.isLt
    simp only [Fin.val_castSucc] at hj
    omega

#print axioms traceSnapshots
end RestlessMatchings.NativeSolver.Binary
