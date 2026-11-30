import Statements.PhysicalPadding
import Statements.BPMScheduler

namespace RestlessMatchings.PhysicalPadding
open Prediction Planning BPM BiasPerturbation
noncomputable section

def listRead {E : Type} {S : E → Type} (x : State S) :
    (es : List E) → Observations S es
  | [] => ()
  | e::es => (x e,listRead x es)

def fill {E : Type} [DecidableEq E] {S : E → Type} (base : State S)
    (M : Finset E) (o : Obs S M) : State S :=
  fun e => if h : e∈M then o ⟨e,h⟩ else base e

variable {E U V : Type} [Fintype E] [DecidableEq E] {S : E → Type}
variable {p : BPM.Prices S} {left : E → U} {right : E → V}

/-- Run the actual post-clearing BPM schedule. Its memory uses exactly the
retained last-state/age update already used by Schedule.model. -/
def scheduleController (s : BPM.Schedule p left right) :
    Controller E S {z : Labels S // p.Valid left right z} Unit where
  policy _ _ := 1
  nonneg _ _ := zero_le_one
  normalized _ := by simp
  retained z _ := s.choose z
  padded z _ := s.pad z
  contains z _ := s.pad_contains z
  update z _ o := by
    let obs := listRead (fill (fun e => (z.val e).1) (s.choose z) o) (s.choose z).toList
    exact ⟨after z.val (s.choose z) obs,s.after_valid z obs⟩

def ageLabels (z : Labels S) : (e : E) → MainRegret.Label (S e) :=
  fun e => .seen (z e).1 (age z e)

def scheduleBeliefs [∀ e, Fintype (S e)] [∀ e, DecidableEq (S e)]
    (P : (e : E) → Matrix (S e) (S e) ℝ) (z : Labels S) : Weights S :=
  ageBeliefs P (fun _ _ => 0) (ageLabels z)

/-- For autonomous Markov channels, the BPM schedule used in the
one-third certificate has exactly the expected physically padded reward. -/
def PhysicalScheduleReward : Prop :=
  ∀ (E U V : Type) [Fintype E] [DecidableEq E] (S : E → Type)
    [∀ e, Fintype (S e)] [∀ e, DecidableEq (S e)]
    (ch : Channels E S) (P : (e : E) → Matrix (S e) (S e) ℝ),
    (∀ e i j, 0 ≤ P e i j) → (∀ e i, ∑ j, P e i j = 1) →
    (∀ e i n, 1 ≤ n → ∀ f, (ch.row e i n).mean f = ∑ j, (P e ^ n) i j * f j) →
    ∀ (p : BPM.Prices S) (left : E → U) (right : E → V) (s : BPM.Schedule p left right)
      (n : ℕ) (z : {z : Labels S // p.Valid left right z}),
      let c := scheduleController s
      productMean (scheduleBeliefs P z.val)
        (physical P c ch.reward c.padded (fun _ _ => 0) n z) =
      blockReward (s.model ch) (fun _ => ()) n z

end
end RestlessMatchings.PhysicalPadding
