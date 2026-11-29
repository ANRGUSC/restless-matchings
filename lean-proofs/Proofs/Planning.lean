import Statements.Planning

namespace RestlessMatchings.Planning

variable {Z A : Type}

private theorem expect_mono (p : Law Z) {f g : Z → ℝ} (h : ∀ x, f x ≤ g x) :
    p.expect f ≤ p.expect g :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x) (p.nonneg x hx)

private theorem expect_const (p : Law Z) (b : ℝ) :
    p.expect (fun _ => b) = b := by
  simp only [Law.expect, ← Finset.sum_mul, p.total, one_mul]

private theorem expect_shift (p : Law Z) (b : ℝ) (f : Z → ℝ) :
    p.expect (fun y => b + f y) = b + p.expect f := by
  simp only [Law.expect, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.total, one_mul]

private theorem expect_sub (p : Law Z) (f g : Z → ℝ) :
    p.expect (fun y => f y - g y) = p.expect f - p.expect g := by
  simp only [Law.expect, mul_sub, Finset.sum_sub_distrib]

private theorem score_close {p q : Model Z A} {h : Z → ℝ} {c : ℝ}
    (hc : Within p q h c) (z : Z) (a : A) :
    score p h z a ≤ score q h z a + c ∧ score q h z a ≤ score p h z a + c := by
  have h₁ := le_abs_self (p.reward z a - q.reward z a)
  have h₂ := neg_le_abs (p.reward z a - q.reward z a)
  have h₃ := le_abs_self ((p.next z a).expect h - (q.next z a).expect h)
  have h₄ := neg_le_abs ((p.next z a).expect h - (q.next z a).expect h)
  have h₅ := hc z a
  unfold score
  constructor <;> linarith

/-- Iterating a uniformly positive drift would violate the upper bound on the bias.
This argument works even when the bias does not attain its supremum. -/
private theorem no_positive_drift (next : Z → Law Z) (h : Z → ℝ) (g b : ℝ)
    (z₀ : Z) (hb : ∀ z, h z ≤ b) (hd : ∀ z, g + h z ≤ (next z).expect h) : g ≤ 0 := by
  have bound (n : ℕ) : ∀ z, h z ≤ b - (n : ℝ) * g := by
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      intro z
      have he := expect_mono (next z) ih
      rw [expect_const] at he
      push_cast
      linarith [hd z]
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - h z₀) / g)
  have hn' := (div_lt_iff₀ hpos).mp hn
  linarith [bound n z₀]

/-- Comparison of optimal gains by running the true-model selector under the fitted model. -/
theorem gain_comparison (p q : Model Z A) (sp : Solution p) (sq : Solution q)
    (c B : ℝ) (hp : SpanAtMost sp.bias B) (hq : SpanAtMost sq.bias B)
    (hc : Within p q sp.bias c) (z₀ : Z) : sp.gain ≤ sq.gain + c := by
  let π := sp.select
  apply sub_nonpos.mp
  apply no_positive_drift (fun z => q.next z (π z)) (fun z => sp.bias z - sq.bias z)
    _ (sp.bias z₀ - sq.bias z₀ + 2 * B) z₀
  · intro z
    dsimp
    linarith [hp z z₀, hq z₀ z]
  · intro z
    rw [expect_sub]
    have ht := sp.attain z
    have hq' := sq.upper z (sp.select z)
    have hc' := (score_close hc z (sp.select z)).1
    dsimp [π, score] at *
    linarith

/-- Telescoping an expected one-slot lower bound yields a finite-block guarantee. -/
theorem block_lower (p : Model Z A) (π : Z → A) (h : Z → ℝ) (g b : ℝ)
    (hb : ∀ z, h z ≤ b) (hd : ∀ z, g + h z ≤ score p h z (π z)) (L : ℕ) :
    ∀ z, (L : ℝ) * g + h z - b ≤ blockReward p π L z := by
  induction L with
  | zero =>
    intro z
    simp only [Nat.cast_zero, zero_mul, zero_add, blockReward]
    linarith [hb z]
  | succ n ih =>
    intro z
    have he := expect_mono (p.next z (π z))
      (f := fun y => ((n : ℝ) * g - b) + h y) (g := blockReward p π n)
      (fun y => by linarith [ih y])
    rw [expect_shift] at he
    have step := hd z
    unfold score at step
    simp only [Nat.cast_succ, add_mul, one_mul, blockReward, score]
    linarith

/-- Paper Lemma “Plug-in policy transfer”. Its premises use the bounded ACOE
solutions supplied by the observation-indexed bias-span lemma. -/
theorem transfer : TransferStatement := by
  intro Z A p q sp sq c B hp hq hcP hcQ L z
  have hgain := gain_comparison p q sp sq c B hp hq hcP z
  have hscaled := mul_le_mul_of_nonneg_left hgain (show 0 ≤ (L : ℝ) by positivity)
  have hblock := block_lower p sq.select sq.bias (sq.gain - c) (sq.bias z + B)
    (fun y => by linarith [hq y z]) (fun y => by
      have heq := sq.attain y
      have hc := (score_close hcQ y (sq.select y)).2
      linarith) L z
  linarith

theorem negative_threshold : NegativeThresholdStatement := by
  intro f w c r d t hf hw hd ht hfeas htight
  by_contra h
  have ht' : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have hstep := mul_lt_mul_of_pos_right ht' hw
  have hchange := mul_le_mul_of_nonpos_right (hf ht) hd.le
  linarith

theorem residual_factor : ResidualFactorStatement := by
  intro ε η hε hη
  have hd : 0 < 4 + ε := by linarith
  have hr := (le_div_iff₀ hd).mp hη
  have hη' : η < 1 := lt_of_le_of_lt hη ((div_lt_one hd).2 (by linarith))
  apply (div_le_iff₀ (by linarith : 0 < 1 - η)).2
  linarith

theorem endpoint_accounting : EndpointAccountingStatement := by
  intro U V E _ _ _ _ _ left right w
  have side {X : Type} [Fintype X] [DecidableEq X] (endpoint : E → X) :
      (∑ x : X, ∑ e : E, if endpoint e = x then w e else 0) = ∑ e : E, w e := by
    rw [Finset.sum_comm]
    simp
  rw [side left, side right, two_mul]

end RestlessMatchings.Planning
