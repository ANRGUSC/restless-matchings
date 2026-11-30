import Statements.Regret
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RestlessMatchings.Regret

theorem cyclicPartition : CyclicPartition := by
  intro m n _ h
  constructor
  · intro c i j eqn
    apply Fin.ext
    have same : i.castLE h = j.castLE h := add_right_cancel eqn
    exact congrArg (fun a : Fin n => a.val) same
  · intro i j
    refine ⟨j - i.castLE h, ?_, ?_⟩
    · simp [channel, add_comm]
    · intro c hc
      apply add_left_cancel (a := i.castLE h)
      simpa [channel, add_comm] using hc

theorem regretDecomposition : RegretDecomposition := by
  intro Ω law good _ T C q H Λ β B δ g v earn htime hH hΛ hβ hB hg hv hMax he hgood hp
  let τ := C*(q+1)
  let L := T-τ
  let K := 2*H*(Λ+Λ^2)*β
  let D := H*(τ:ℝ)+K*T+2*B
  let fail := fun x => if good x then (0:ℝ) else 1
  have decomp : (T:ℝ) = (L:ℝ)+(τ:ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel htime).symm
  have lT : (L:ℝ) ≤ T := by exact_mod_cast Nat.sub_le T τ
  have kn : 0 ≤ K := by dsimp [K]; positivity
  have d0 : 0 ≤ D := by dsimp only [D]; positivity
  have hs (x : Ω) : v ≤ earn x + (D + (H*T)*fail x) := by
    by_cases hx : good x
    · have h := hgood x hx
      change (L:ℝ)*g - 2*(L:ℝ)*H*(Λ+Λ^2)*β-B ≤ earn x at h
      have lt := mul_le_mul_of_nonneg_left lT kn
      have ex := mul_le_mul_of_nonneg_left hg (show 0 ≤ (τ:ℝ) by positivity)
      have split : (T:ℝ)*g = (L:ℝ)*g+(τ:ℝ)*g := by rw [decomp, add_mul]
      simp only [fail, if_pos hx, mul_zero, add_zero, D, K] at *
      linarith
    · simp only [fail, if_neg hx, mul_one]
      linarith [he x]
  have mean := law.mono (fun _ => v) _ hs
  rw [law.constant, law.add earn, law.add (fun _ => D), law.constant, law.scale] at mean
  have p := mul_le_mul_of_nonneg_left hp (show 0 ≤ H*(T:ℝ) by positivity)
  change H*T*law.mean fail ≤ _ at p
  simp only [D, K, τ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at mean
  linarith

#print axioms cyclicPartition
#print axioms regretDecomposition

end RestlessMatchings.Regret
