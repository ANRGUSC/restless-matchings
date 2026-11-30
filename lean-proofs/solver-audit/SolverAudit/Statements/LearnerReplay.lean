import SolverAudit.Statements.LearnerRecorder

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

end RestlessMatchings.NativeSolver
