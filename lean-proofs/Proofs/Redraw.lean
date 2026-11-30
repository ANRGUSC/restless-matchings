import Statements.Redraw
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RestlessMatchings

open scoped BigOperators
open Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Averaging twice from a common distribution has the same effect as
    averaging once. Expanding the two retention/redraw choices then yields
    the product of the retention probabilities. -/
theorem redrawKernel_mul (s t : ℝ) (π : S → ℝ) (hπ : ∑ j, π j = 1) :
    redrawKernel s π * redrawKernel t π = redrawKernel (s * t) π := by
  let J : Matrix S S ℝ := Matrix.of (fun _ j => π j)
  have hJ : J * J = J := by
    ext i j
    change (∑ k, π k * π j) = π j
    rw [← Finset.sum_mul, hπ, one_mul]
  change (s • (1 : Matrix S S ℝ) + (1 - s) • J) *
      (t • (1 : Matrix S S ℝ) + (1 - t) • J) =
      (s * t) • (1 : Matrix S S ℝ) + (1 - s * t) • J
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, hJ, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem redrawKernel_pow (θ : ℝ) (π : S → ℝ) (hπ : ∑ j, π j = 1) (t : ℕ) :
    redrawKernel θ π ^ t = redrawKernel (θ ^ t) π := by
  induction t with
  | zero => simp [redrawKernel]
  | succ t ih => rw [pow_succ, ih, redrawKernel_mul _ _ _ hπ, pow_succ]

theorem monotoneSeparable_of_persistentRedraw {P : Matrix S S ℝ}
    (h : PersistentRedraw P) : MonotoneSeparable P := by
  obtain ⟨θ, π, hθ, hθ', _, hπ, rfl⟩ := h
  refine ⟨fun _ a => 1 - θ ^ (a + 1), fun _ j => π j, ?_, ?_, ?_⟩
  · intro i
    simpa using sub_pos.mpr hθ'
  · intro i
    apply monotone_nat_of_le_succ
    intro n
    change 1 - θ ^ (n + 1) ≤ 1 - θ ^ ((n + 1) + 1)
    rw [pow_succ θ (n + 1)]
    nlinarith [pow_nonneg hθ (n + 1), mul_nonneg (pow_nonneg hθ (n+1))
      (sub_nonneg.mpr hθ'.le)]
  · intro a i j hij
    rw [redrawKernel_pow _ _ hπ]
    simp [redrawKernel, Matrix.one_apply, hij]

/-- A finite maximum principle, also usable with unnormalised positive
    weights. Taking an index of largest f forces every deficit to vanish. -/
private theorem weighted_constant [Nonempty S] (W : S → S → ℝ)
    (hw : ∀ i j, 0 < W i j) (f : S → ℝ)
    (h : ∀ i, ∑ k, W i k * (f i - f k) = 0) :
    ∀ i j, f i = f j := by
  classical
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hmax (k : S) : f k ≤ f m := hm k (Finset.mem_univ k)
  have heq (k : S) : f k = f m := by
    have hz : W m k * (f m - f k) ≤ 0 := by
      rw [← h m]
      exact Finset.single_le_sum (f := fun j => W m j * (f m - f j))
        (fun j _ => mul_nonneg (hw m j).le (sub_nonneg.mpr (hmax j))) (Finset.mem_univ k)
    by_contra hne
    exact (not_lt_of_ge hz) (mul_pos (hw m k) (sub_pos.mpr ((hmax k).lt_of_ne hne)))
  exact fun i j => (heq i).trans (heq j).symm

/-- A matrix with zero row sums is determined by its off-diagonal entries. -/
private theorem eq_of_offDiag_of_zeroRows {X Y : Matrix S S ℝ}
    (hx : ∀ i, ∑ k, X i k = 0) (hy : ∀ i, ∑ k, Y i k = 0)
    (hoff : ∀ i j, i ≠ j → X i j = Y i j) : X = Y := by
  ext i j
  by_cases hij : i = j
  · subst j
    have he : ∑ k ∈ Finset.univ.erase i, X i k = ∑ k ∈ Finset.univ.erase i, Y i k :=
      Finset.sum_congr rfl fun k hk => hoff i k (Finset.ne_of_mem_erase hk).symm
    have h₁ := Finset.sum_erase_add Finset.univ (X i) (Finset.mem_univ i)
    have h₂ := Finset.sum_erase_add Finset.univ (Y i) (Finset.mem_univ i)
    linarith [hx i, hy i]
  · exact hoff i j hij

section Forward

variable [Nontrivial S]

/-- From a row-dependent proportionality between the first two off-diagonal
    transition laws, the two-step matrix identity forces a common multiplier. -/
private theorem persistentRedraw_of_two_ages (P : Matrix S S ℝ)
    (hpos : ∀ i j, 0 < P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (d : S → ℝ) (hd : ∀ i, 0 ≤ d i)
    (h₂ : ∀ i j, i ≠ j → (P * P) i j = (1 + d i) * P i j) :
    PersistentRedraw P := by
  classical
  let A := P - 1
  let D := Matrix.diagonal d
  have hA (i : S) : ∑ j, A i j = 0 := by
    simp [A, Matrix.one_apply, Finset.sum_sub_distrib, hrow]
  have hPA : P * A = D * A := by
    apply eq_of_offDiag_of_zeroRows
    · intro i
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hA, mul_zero, Finset.sum_const_zero]
    · intro i
      simp [D, Matrix.diagonal_mul, ← Finset.mul_sum, hA]
    · intro i j hij
      change (P * (P - 1)) i j = (Matrix.diagonal d * (P - 1)) i j
      rw [mul_sub, mul_one, Matrix.sub_apply, h₂ i j hij, Matrix.diagonal_mul]
      simp [Matrix.one_apply, hij]
      <;> ring
  have hcomm : A * P = P * A := by simp [A, sub_mul, mul_sub]
  have hmid : P * (D * A) = D * (P * A) := by
    calc
      P * (D * A) = P * (P * A) := by rw [← hPA]
      _ = (P * A) * P := by rw [Matrix.mul_assoc, hcomm]
      _ = (D * A) * P := by rw [hPA]
      _ = D * (P * A) := by rw [Matrix.mul_assoc, hcomm]
  have hdiff (i : S) : ∑ k, (P i k * P k i) * (d i - d k) = 0 := by
    have he := congrArg (fun M : Matrix S S ℝ => M i i) hmid
    have he' : (∑ k, P i k * (d k * A k i)) = d i * ∑ k, P i k * A k i := by
      change (P * (Matrix.diagonal d * A)) i i =
        (Matrix.diagonal d * (P * A)) i i at he
      rw [Matrix.diagonal_mul] at he
      change (∑ k, P i k * ((Matrix.diagonal d * A) k i)) =
        d i * ∑ k, P i k * A k i at he
      simpa only [Matrix.diagonal_mul] using he
    rw [Finset.mul_sum] at he'
    calc
      _ = ∑ k, (d i * (P i k * A k i) - P i k * (d k * A k i)) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = i
        · subst k
          ring
        · simp [A, Matrix.one_apply, hk]
          <;> ring
      _ = 0 := by rw [Finset.sum_sub_distrib, he', sub_self]
  have hdconst := weighted_constant (fun i k => P i k * P k i)
    (fun i k => mul_pos (hpos i k) (hpos k i)) d hdiff
  let o : S := Classical.arbitrary S
  let θ := d o
  have hD : D = θ • (1 : Matrix S S ℝ) := by
    ext i j
    by_cases h : i = j
    · subst j
      simpa [D, Matrix.diagonal_apply, Matrix.one_apply, θ] using hdconst i o
    · simp [D, Matrix.diagonal_apply, Matrix.one_apply, h]
  let R := P - θ • (1 : Matrix S S ℝ)
  have hR : P * R = R := by
    have hp : P * P - P = θ • P - θ • 1 := by
      simpa [A, hD, mul_sub, smul_mul_assoc, smul_sub] using hPA
    change P * (P - θ • 1) = P - θ • 1
    rw [mul_sub, mul_smul_comm, mul_one]
    calc
      _ = ((P * P - P) - θ • P) + P := by abel
      _ = _ := by rw [hp]; abel
  have hcol (j : S) (i k : S) : R i j = R k j := by
    apply weighted_constant P hpos (fun l => R l j) _ i k
    intro l
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]
    exact sub_eq_zero.mpr (congrArg (fun M : Matrix S S ℝ => M l j) hR).symm
  let ω := R o
  have hω (j : S) : 0 < ω j := by
    obtain ⟨i, hi⟩ := exists_ne j
    change 0 < R o j
    rw [hcol j o i]
    simpa [R, Matrix.one_apply, hi] using hpos i j
  have hsum : ∑ j, ω j = 1 - θ := by
    simp [ω, R, Matrix.one_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow]
  have hmass : 0 < 1 - θ := by
    rw [← hsum]
    exact Finset.sum_pos (fun j _ => hω j) Finset.univ_nonempty
  refine ⟨θ, fun j => ω j / (1 - θ), hd o, by linarith, fun j => (div_pos (hω j) hmass).le,
    ?_, ?_⟩
  · rw [← Finset.sum_div, hsum, div_self hmass.ne']
  · ext i j
    have he : P i j - θ * (1 : Matrix S S ℝ) i j = ω j := hcol j i o
    change P i j = θ * (1 : Matrix S S ℝ) i j + (1 - θ) * (ω j / (1 - θ))
    have hc : (1 - θ) * (ω j / (1 - θ)) = ω j := by field_simp [hmass.ne']
    rw [hc]
    linarith

theorem persistentRedraw_of_monotoneSeparable (P : Matrix S S ℝ)
    (hpos : ∀ i j, 0 < P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (hsep : MonotoneSeparable P) : PersistentRedraw P := by
  obtain ⟨f, ν, hf, hm, h⟩ := hsep
  apply persistentRedraw_of_two_ages P hpos hrow (fun i => f i 1 / f i 0 - 1)
  · intro i
    exact sub_nonneg.mpr ((le_div_iff₀ (hf i)).mpr (by simpa using hm i (Nat.zero_le 1)))
  · intro i j hij
    have h₁ : P i j = f i 0 * ν i j := by simpa using h 0 i j hij
    have h₂ : (P * P) i j = f i 1 * ν i j := by simpa [pow_two] using h 1 i j hij
    rw [h₁, h₂]
    field_simp [(hf i).ne']
    <;> ring

theorem redrawCharacterization : RedrawCharacterization S := by
  intro P hp hr
  exact ⟨persistentRedraw_of_monotoneSeparable P hp hr,
    monotoneSeparable_of_persistentRedraw⟩

end Forward

theorem paperRedrawCharacterization : PaperRedrawCharacterization := by
  intro S _ _ _
  exact redrawCharacterization

#print axioms paperRedrawCharacterization

end RestlessMatchings
