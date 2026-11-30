import Statements.Horizon
import Mathlib.Tactic.Linarith

namespace RestlessMatchings.Horizon

private theorem comparison {Z A : Type} (p : Process Z A) (u v : Z → ℝ) (d : ℝ)
    (h : ∀ x, u x ≤ v x + d) (z : Z) (a : A) :
    backup p u z a ≤ backup p v z a + d := by
  have h' := (p.next z a).mono u (fun x => v x + d) h
  rw [(p.next z a).add v (fun _ => d), (p.next z a).constant] at h'
  dsimp [backup]
  linarith

theorem finitePlanningComparison : FinitePlanningComparison := by
  intro Z A p q vp vq K err
  have bounds (n : ℕ) : ∀ z, vp.value n z ≤ vq.value n z + n*K ∧
      vq.value n z ≤ vp.value n z + n*K ∧
      vq.value n z ≤ rollout p vq.select n z + n*K := by
    induction n with
    | zero =>
      intro z
      simp [vp.zero, vq.zero, rollout]
    | succ n ih =>
      intro z
      obtain ⟨_, hp⟩ := abs_le.mp (err n z (vp.select n z))
      obtain ⟨hq, _⟩ := abs_le.mp (err n z (vq.select n z))
      have h₁ := comparison p _ _ _ (fun x => (ih x).1) z (vp.select n z)
      have h₂ := comparison p _ _ _ (fun x => (ih x).2.1) z (vq.select n z)
      have h₃ := comparison p _ _ _ (fun x => (ih x).2.2) z (vq.select n z)
      have up := vp.upper n z (vq.select n z)
      have uq := vq.upper n z (vp.select n z)
      have ep := vp.equality n z
      have eq := vq.equality n z
      simp only [rollout, Nat.cast_succ, add_mul, one_mul]
      constructor
      · linarith
      constructor <;> linarith
  intro n z
  obtain ⟨a,b,c⟩ := bounds n z
  constructor
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · linarith

theorem biasBridge : BiasBridge := by
  intro Z A p vp g B h acoe span n z₀
  have bound (k : ℕ) : ∀ z, vp.value k z ≤ h z + ((k:ℝ)*g + B - h z₀) := by
    induction k with
    | zero =>
      intro z
      rw [vp.zero]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      linarith [span z₀ z]
    | succ k ih =>
      intro z
      have step := comparison p _ _ _ ih z (vp.select k z)
      have upper := acoe z (vp.select k z)
      rw [vp.equality]
      push_cast
      linarith
  linarith [bound n z₀]

#print axioms finitePlanningComparison
#print axioms biasBridge

end RestlessMatchings.Horizon
