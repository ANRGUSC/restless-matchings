import Statements.QueueClearing

namespace RestlessMatchings.Planning.BPM
open RestlessMatchings.Prediction
noncomputable section

/-- At the start, every retained edge is in the queue. Later, every
retained edge outside the queue has already returned a bad observation. -/
def QueueInvariant {E : Type} {S : E → Type} (p : Prices S) (es : List E) (z : Labels S) : Prop :=
  ∀ e, 0 < p.w e → e ∉ es → 0 ≤ p.drift e (z e).1

def isBad {E : Type} {S : E → Type} (p : Prices S) := fun e i => decide (0 ≤ p.drift e i)

/-- Realized expected total reward before and after clearing. The per-slot
clearing reward may include extra padding rewards. The post-clearing
continuation receives the actual labels produced by this queue. -/
def queueEarned {E : Type} [DecidableEq E] {S : E → Type} (ch : Channels E S) (p : Prices S)
    (pay : Labels S → E → ℝ) (run : ℕ → Labels S → ℝ) : ℕ → List E → Labels S → ℝ
  | 0, _, _ => 0
  | n+1, [], z => run (n+1) z
  | n+1, e :: es, z => pay z e + (ch.predictive z e).mean fun x =>
      queueEarned ch p pay run n (if isBad p e x then es else e::es) (clearingUpdate z e x)

/-- A post-clearing uniform finite-horizon reward floor carries over to
the whole run. The loss is at most the target per-slot rate times the
actual expected time spent clearing, even if the horizon expires early. -/
def ClearedRewardStatement : Prop :=
  ∀ {U V E : Type} [Fintype E] [DecidableEq E] {S : E → Type}
    (ch : Channels E S) (p : Prices S) (left : E → U) (right : E → V)
    (pay : Labels S → E → ℝ) (run : ℕ → Labels S → ℝ) (g B : ℝ),
    0 ≤ B → (∀ z e, 0 ≤ pay z e) →
    (∀ n z, p.Valid left right z → n*g-B ≤ run n z) →
    ∀ n es z, QueueInvariant p es z →
      n*g-B-g*queueSlots ch (isBad p) n es z ≤ queueEarned ch p pay run n es z

end
end RestlessMatchings.Planning.BPM
