import SolverAudit.LearnerRecorder

namespace RestlessMatchings.NativeSolver
open MainRegret RedrawRegret RedrawRuntime

def firstPacket {m n q : ℕ} [NeZero n] (hmn : m ≤ n) (b : Fin n) (s : MainRegret.Edge m n → ℕ)
    (hist : Data (fun e => Fin (s e+1)) q) :=
  blockFeedback hmn b s (fun i => (hist (i,Regret.channel hmn i b)).1)

def laterPackets {m n} [NeZero n] (hmn : m ≤ n) (b : Fin n) (s : MainRegret.Edge m n → ℕ) :
    (q : ℕ) → Data (fun e => Fin (s e+1)) q → List (List (MatchingCost.Edge × List Bool))
  | 0, _ => []
  | q+1, hist =>
    let tail : Data (fun e => Fin (s e+1)) q := fun e => (hist e).2
    firstPacket hmn b s tail :: laterPackets hmn b s q tail

def replayPackets (key : MatchingCost.Edge) (start : Buffer) :
    List (List (MatchingCost.Edge × List Bool)) → Buffer
  | [] => start
  | frame::frames => replayPackets key (recordFeedback key frame start).1 frames

private theorem actualPacket {m n q} [NeZero n] (hmn : m ≤ n) (b : Fin n)
    (s : MainRegret.Edge m n → ℕ) (hist : Data (fun e => Fin (s e+1)) q) (i : Fin m) :
    let e : MainRegret.Edge m n := (i,Regret.channel hmn i b)
    (Labels.rowLookup (e.1.val.bits,e.2.val.bits) (firstPacket hmn b s hist)).1=some (hist e).1.val.bits := by
  intro e
  apply Labels.lookupMember
  · simp only [firstPacket,blockFeedback,List.map_map]
    apply (List.nodup_finRange m).map
    intro a c eqn
    apply Fin.ext
    simpa only [Function.comp_apply,RedrawRuntime.Binary.bitval] using congrArg (fun z : MatchingCost.Edge => RedrawRuntime.Binary.value z.1) eqn
  · exact List.mem_map.mpr ⟨i,by simp,rfl⟩

private theorem remaining {m n} [NeZero n] (hmn : m ≤ n) (b : Fin n) (s : MainRegret.Edge m n → ℕ)
    (i : Fin m) (q : ℕ) (hist : Data (fun e => Fin (s e+1)) q) (tape : CounterTape) :
    let e := (i,Regret.channel hmn i b)
    let key := (i.val.bits,e.2.val.bits)
    let out := replayPackets key (some (hist e).1.val.bits,tape) (laterPackets hmn b s q hist)
    out=(some (finalState (hist e).1 q (hist e).2).val.bits,
      RedrawRuntime.Binary.observePath tape (hist e).1 q (hist e).2) := by
  induction q generalizing tape with
  | zero => rfl
  | succ q ih =>
    let e := (i,Regret.channel hmn i b)
    let tail : Data (fun e => Fin (s e+1)) q := fun e => (hist e).2
    let next := (RedrawRuntime.Binary.observe (hist e).1.val.bits (tail e).1.val.bits tape).1
    have got := actualPacket hmn b s tail i
    change (Labels.rowLookup (i.val.bits,e.2.val.bits) (firstPacket hmn b s tail)).1=some (tail e).1.val.bits at got
    have update : (recordFeedback (i.val.bits,e.2.val.bits) (firstPacket hmn b s tail)
        (some (hist e).1.val.bits,tape)).1 = (some (tail e).1.val.bits,next) := by
      simp only [recordFeedback,got]; rfl
    change replayPackets _ (recordFeedback _ _ _).1 _=_
    rw [update]
    exact ih tail next

/-- Replay the complete physical feedback of a cyclic cover block from
its blank buffer. This computes both the last input state used at clearing
and the exact binary count cells subsequently passed to the fitting LP. -/
theorem replayObservedBlock {m n q : ℕ} [NeZero n] (hmn : m ≤ n) (s : MainRegret.Edge m n → ℕ)
    (hist : Data (fun e => Fin (s e+1)) q) (e : MainRegret.Edge m n) :
    let b := coverIndex hmn e
    let key := (e.1.val.bits,e.2.val.bits)
    let tape := RedrawRuntime.Binary.countTable (fun _ _ : Fin (s e+1) => 0)
    let out := replayPackets key (none,tape) (firstPacket hmn b s hist::laterPackets hmn b s q hist)
    out = (some (finalState (hist e).1 q (hist e).2).val.bits,
      (RedrawRuntime.Binary.keys (s e+1)).map fun k =>
        RedrawRuntime.Binary.CounterCell.mk k.1.val.bits k.2.val.bits (observedCounts hist e k.1 k.2)) := by
  intro b key tape out
  have pair (j : Fin m) (k : Fin n) (eqn : Regret.channel hmn j b=k) :
      let e' := (j,k)
      let t := RedrawRuntime.Binary.countTable (fun _ _ : Fin (s e'+1) => 0)
      replayPackets (j.val.bits,k.val.bits) (none,t) (firstPacket hmn b s hist::laterPackets hmn b s q hist) =
        (some (finalState (hist e').1 q (hist e').2).val.bits, (RedrawRuntime.Binary.keys (s e'+1)).map fun idx =>
          RedrawRuntime.Binary.CounterCell.mk idx.1.val.bits idx.2.val.bits (observedCounts hist e' idx.1 idx.2)) := by
    subst k
    intro e' t
    have head := actualPacket hmn b s hist j
    change (Labels.rowLookup (j.val.bits,e'.2.val.bits) (firstPacket hmn b s hist)).1=some (hist e').1.val.bits at head
    have update : (recordFeedback (j.val.bits,e'.2.val.bits) (firstPacket hmn b s hist) (none,t)).1=
        (some (hist e').1.val.bits,t) := by simp only [recordFeedback,head]
    rw [replayPackets,update,remaining]
    exact congrArg (fun body => (some (finalState (hist e').1 q (hist e').2).val.bits,body)) (recordedHistory s hist e')
  apply pair e.1 e.2
  simp [Regret.channel,b,coverIndex,add_comm]

#print axioms replayObservedBlock
end RestlessMatchings.NativeSolver
