import Statements.Clearing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Archimedean

namespace RestlessMatchings.Planning.BPM
open scoped BigOperators

variable {S : Type} [Fintype S]

private theorem survival_bound (P : S → S → ℝ) (bad : S → Bool) (hP : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i, ∑ j, P i j = 1) (n : ℕ) : ∀ i, 0 ≤ survive P bad n i ∧ survive P bad n i ≤ 1 := by
  induction n with
  | zero => intro i; simp only [survive]; split <;> norm_num
  | succ n ih =>
    intro i
    simp only [survive]
    split
    · norm_num
    · refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hP i j) (ih j).1), ?_⟩
      calc
        _ ≤ ∑ j, P i j * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).2 (hP i j)
        _ = 1 := by simpa using hs i

private theorem survival_dec (P : S → S → ℝ) (bad : S → Bool) (hP : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i, ∑ j, P i j = 1) (n : ℕ) : ∀ i, survive P bad (n+1) i ≤ survive P bad n i := by
  induction n with
  | zero =>
    intro i
    by_cases h : bad i = true
    · simp [survive,h]
    · simpa only [survive, if_neg h] using (survival_bound P bad hP hs 1 i).2
  | succ n ih =>
    intro i
    change (if bad i then 0 else ∑ j, P i j * survive P bad (n+1) j) ≤
      (if bad i then 0 else ∑ j, P i j * survive P bad n j)
    split
    · rfl
    · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hP i j)

private theorem strict_hit (P : S → S → ℝ) (bad : S → Bool) (hP : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i, ∑ j, P i j = 1) {i b : S} (hb : bad b = true)
    (path : Relation.ReflTransGen (fun k l => 0 < P k l) i b) :
    ∃ n, survive P bad n i < 1 := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, by simp [survive,hb]⟩
  | @head i j hij _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n+1, ?_⟩
    by_cases h : bad i = true
    · simp [survive,h]
    · simp only [survive, if_neg h]
      have all (k : S) : 0 ≤ P i k * (1 - survive P bad n k) :=
        mul_nonneg (hP i k) (sub_nonneg.mpr (survival_bound P bad hP hs n k).2)
      have pos : 0 < ∑ k, P i k * (1 - survive P bad n k) :=
        (mul_pos hij (sub_pos.mpr hn)).trans_le (Finset.single_le_sum (fun k _ => all k)
          (Finset.mem_univ j))
      simpa only [mul_sub, mul_one, Finset.sum_sub_distrib, hs i, sub_pos] using pos

/-- Summing the recurrence over a sliding window avoids an infinite series.
This also covers truncated exploitation blocks. -/
theorem survival_block_bound (P : S → S → ℝ) (bad : S → Bool) (hP : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i, ∑ j, P i j = 1) (k : ℕ) (ρ : ℝ) (hρ : ρ < 1)
    (hblock : ∀ i, survive P bad k i ≤ ρ * survive P bad 0 i) (i : S) (T : ℕ) :
    (∑ n ∈ Finset.range T, survive P bad n i) ≤ (k : ℝ) / (1-ρ) := by
  have iterate (n : ℕ) : ∀ j, survive P bad (k+n) j ≤ ρ * survive P bad n j := by
    induction n with
    | zero => simpa using hblock
    | succ n ih =>
      intro j
      rw [Nat.add_succ]
      change (if bad j then 0 else ∑ l, P j l * survive P bad (k+n) l) ≤
        ρ * (if bad j then 0 else ∑ l, P j l * survive P bad n l)
      split
      · simp
      · rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro l _
        simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (ih l) (hP j l)
  let sumTail := ∑ n ∈ Finset.range T, survive P bad n i
  have larger : sumTail ≤ ∑ n ∈ Finset.range (k+T), survive P bad n i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun n _ _ => (survival_bound P bad hP hs n i).1)
  have prefixBound : (∑ n ∈ Finset.range k, survive P bad n i) ≤ k := by
    simpa using Finset.sum_le_sum (s := Finset.range k) (g := fun _ => (1:ℝ))
      (fun n _ => (survival_bound P bad hP hs n i).2)
  have tailBound : (∑ n ∈ Finset.range T, survive P bad (k+n) i) ≤ ρ * sumTail := by
    rw [show ρ * sumTail = ∑ n ∈ Finset.range T, ρ * survive P bad n i from Finset.mul_sum ..]
    apply Finset.sum_le_sum
    exact fun n _ => iterate n i
  rw [Finset.sum_range_add] at larger
  apply (le_div_iff₀ (sub_pos.mpr hρ)).2
  change sumTail * (1-ρ) ≤ k
  linarith

theorem clearing : ClearingStatement := by
  intro S _ P bad hP hs hbad hconn
  classical
  obtain ⟨b, hb⟩ := hbad
  letI : Nonempty S := ⟨b⟩
  have good (i : S) := strict_hit P bad hP hs hb (hconn i b)
  choose time hit using good
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ time Finset.univ_nonempty
  let k := max 1 (time m)
  have hk (i : S) : survive P bad k i < 1 := by
    have dec : Antitone (fun n => survive P bad n i) :=
      antitone_nat_of_succ_le (fun n => survival_dec P bad hP hs n i)
    exact (dec ((hm i (Finset.mem_univ _)).trans (le_max_right 1 (time m)))).trans_lt (hit i)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (survive P bad k) Finset.univ_nonempty
  let ρ := survive P bad k j
  refine ⟨(k : ℝ)/(1-ρ), fun i T => survival_block_bound P bad hP hs k ρ (hk j) ?_ i T⟩
  intro i
  by_cases h : bad i = true
  · have hz (n : ℕ) : survive P bad n i = 0 := by cases n <;> simp [survive,h]
    simp [hz]
  · change _ ≤ ρ * (if bad i then 0 else 1)
    simpa only [if_neg h, mul_one, ρ] using hj i (Finset.mem_univ _)

/-- A minimum-potential state is bad, as required by the clearing phase. -/
theorem minimum_is_bad {D : Type} (K : ThresholdData S D) (v : S → ℝ) (i : S)
    (hi : ∀ j, v i ≤ v j) : 0 ≤ K.drift v i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (K.weight_nonneg i j) (sub_nonneg.mpr (hi j))

/-- When every trial puts at least p₀ on one bad state, the bound
strengthens to 1/p₀ expected additional plays, uniformly in the cutoff. -/
theorem clearing_positive (P : S → S → ℝ) (bad : S → Bool) (p₀ : ℝ)
    (hp₀ : 0 < p₀) (hP : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1)
    (b : S) (hb : bad b = true) (hentry : ∀ i, p₀ ≤ P i b) (i : S) (T : ℕ) :
    (∑ n ∈ Finset.range T, survive P bad n i) ≤ 1 / p₀ := by
  classical
  have step (j : S) : survive P bad 1 j ≤ (1-p₀) * survive P bad 0 j := by
    by_cases h : bad j = true
    · simp [survive,h]
    · have nonneg (l : S) : 0 ≤ P j l * (1 - survive P bad 0 l) :=
        mul_nonneg (hP j l) (sub_nonneg.mpr (survival_bound P bad hP hs _ _).2)
      have hsum := Finset.single_le_sum (fun l _ => nonneg l) (Finset.mem_univ b)
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hs j] at hsum
      have hz : survive P bad 0 b = 0 := by simp [survive,hb]
      rw [hz, mul_zero, sub_zero] at hsum
      change (if bad j then 0 else ∑ l, P j l * survive P bad 0 l) ≤
        (1-p₀) * (if bad j then 0 else 1)
      simp only [if_neg h, mul_one]
      linarith [hentry j]
  have h := survival_block_bound P bad hP hs 1 (1-p₀) (by linarith) step i T
  simpa using h

#print axioms clearing
#print axioms clearing_positive

end RestlessMatchings.Planning.BPM
