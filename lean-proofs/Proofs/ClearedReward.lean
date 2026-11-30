import Statements.ClearedReward
import Proofs.QueueClearing

namespace RestlessMatchings.Planning.BPM
open RestlessMatchings.Prediction
open scoped BigOperators

theorem full_queue_invariant {E : Type} [Fintype E] [DecidableEq E] {S : E → Type}
    (p : Prices S) (z : Labels S) :
    QueueInvariant p (Finset.univ.filter (fun e => 0 < p.w e)).toList z := by
  intro e hw hn
  exact (hn (by simpa only [Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and] using hw)).elim

theorem cleared_valid {U V E : Type} [Fintype E] [DecidableEq E] {S : E → Type}
    (p : Prices S) (left : E → U) (right : E → V) {z : Labels S} (h : QueueInvariant p [] z) :
    p.Valid left right z := by
  have none (e : E) : e ∉ p.good z := by
    intro he
    obtain ⟨hw,hd⟩ := (Finset.mem_filter.mp he).2
    exact (not_lt_of_ge (h e hw (by simp))) hd
  exact ⟨⟨fun e he => (none e he).elim, fun e he => (none e he).elim⟩,
    fun e he => (none e he).elim⟩

theorem clearing_invariant {E : Type} [DecidableEq E] {S : E → Type} (p : Prices S) (e : E)
    (es : List E) (z : Labels S) (x : S e) (h : QueueInvariant p (e::es) z) :
    QueueInvariant p (if isBad p e x then es else e::es) (clearingUpdate z e x) := by
  intro j hw hn
  by_cases he : j=e
  · subst j
    by_cases hb : 0 ≤ p.drift e x
    · simpa [clearingUpdate] using hb
    · simp [isBad,hb] at hn
  · have hmem : j ∉ es := fun h' => hn (by split <;> simp [h'])
    have old := h j hw (by simpa using And.intro he hmem)
    simpa only [clearingUpdate,Function.update_of_ne he,aged] using old

theorem cleared_reward : ClearedRewardStatement := by
  intro U V E _ _ S ch p left right pay run g B hB hpay floor n
  induction n with
  | zero => intros; simpa [queueSlots,queueEarned] using hB
  | succ n ih =>
    intro es z h
    cases es with
    | nil => simpa only [queueEarned,queueSlots,mul_zero,sub_zero] using
        (floor (n+1) z (cleared_valid p left right h))
    | cons e es =>
      let μ := ch.predictive z e
      let next := fun x => if isBad p e x then es else e::es
      let slots := fun x => queueSlots ch (isBad p) n (next x) (clearingUpdate z e x)
      let earned := fun x => queueEarned ch p pay run n (next x) (clearingUpdate z e x)
      have h := μ.mono (fun x => ((n:ℝ)*g-B) + (-g)*slots x) earned (fun x => by
        have hx := ih (next x) (clearingUpdate z e x) (clearing_invariant p e es z x h)
        change _ ≤ earned x at hx
        change _ - g*slots x ≤ earned x at hx
        linarith)
      rw [μ.add, μ.constant, μ.scale] at h
      change (n+1 : ℕ)*g-B-g*(1+μ.mean slots) ≤ pay z e + μ.mean earned
      push_cast
      linarith [hpay z e]

#print axioms cleared_reward
end RestlessMatchings.Planning.BPM
