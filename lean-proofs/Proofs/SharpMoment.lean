import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Proofs.Estimation

namespace RestlessMatchings.Estimation.Sharp
open RestlessMatchings.Prediction

/-- The slope of the log moment is the tilted success probability.
Its derivative is at most 1/4, so integrating twice costs t²/8. -/
private theorem log_moment (p t : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (ht : 0 ≤ t) :
    Real.log (1-p+p*Real.exp t) ≤ p*t+t^2/8 := by
  let f (x : ℝ) := 1-p+p*Real.exp x
  let g (x : ℝ) := p*Real.exp x / f x
  have pos (x : ℝ) : 0 < f x := by
    rcases hp.1.eq_or_lt with h|h
    · simp [f, ← h]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2) (mul_pos h (Real.exp_pos x))
  have df (x : ℝ) : HasDerivAt f (p*Real.exp x) x :=
    ((Real.hasDerivAt_exp x).const_mul p).const_add (1-p)
  have dg (x : ℝ) : HasDerivAt g
      ((p*Real.exp x*f x-p*Real.exp x*(p*Real.exp x))/(f x)^2) x :=
    ((Real.hasDerivAt_exp x).const_mul p).div (df x) (pos x).ne'
  have mono : Monotone (fun x => p+x/4-g x) := by
    apply monotone_of_hasDerivAt_nonneg
      (fun x => (((hasDerivAt_id' x).div_const 4).const_add p).sub (dg x))
    intro x
    simp only [Pi.zero_apply]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (sq_pos_of_pos (pos x))).mpr
    nlinarith [sq_nonneg (f x-2*(p*Real.exp x))]
  have bound (x : ℝ) (hx : 0 ≤ x) : g x ≤ p+x/4 := by
    have h := mono hx
    have hz : g 0 = p := by simp [g,f]
    dsimp only at h
    linarith
  let H (x : ℝ) := p*x+x^2/8-Real.log (f x)
  have dH (x : ℝ) : HasDerivAt H (p+2*x/8-g x) x := by
    simpa [g] using (((hasDerivAt_id' x).const_mul p).add
      ((hasDerivAt_pow 2 x).div_const 8)).sub ((df x).log (pos x).ne')
  have inc : MonotoneOn H (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ => (dH x).continuousAt.continuousWithinAt)
      (fun x _ => (dH x).hasDerivWithinAt)
      (fun x hx => by linarith [bound x (interior_subset hx)])
  have h := inc (Set.self_mem_Ici) ht ht
  have hz : H 0 = 0 := by simp [H,f]
  rw [hz] at h
  exact sub_nonneg.mp h

theorem bernoulli_mgf {S : Type} (μ : Law S) (F : S → Prop) {t : ℝ} (ht : 0 ≤ t) :
    μ.mean (fun y => Real.exp (t * (indicator F y - probability μ F))) ≤ Real.exp (t^2/8) := by
  classical
  let p := probability μ F
  have hp : 0 ≤ p ∧ p ≤ 1 := mean_unit _ (indicator_unit F)
  have he (y : S) : Real.exp (t*(indicator F y-p)) =
      Real.exp (-t*p)*(1+(Real.exp t-1)*indicator F y) := by
    by_cases h : F y
    · simp only [indicator, if_pos h, mul_one, add_sub_cancel]
      rw [show t*(1-p) = -t*p+t by ring, Real.exp_add]
    · simp [indicator,h,neg_mul]
  calc
    _ = μ.mean (fun y => Real.exp (-t*p)*(1+(Real.exp t-1)*indicator F y)) :=
      congrArg μ.mean (funext he)
    _ = Real.exp (-t*p)*(1-p+p*Real.exp t) := by
      rw [μ.scale, μ.add, μ.constant, μ.scale]
      unfold p probability
      ring
    _ ≤ Real.exp (-t*p)*Real.exp (p*t+t^2/8) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rcases le_or_gt (1-p+p*Real.exp t) 0 with h|h
      · exact h.trans (Real.exp_pos _).le
      exact (Real.log_le_iff_le_exp h).mp (log_moment p t hp ht)
    _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring

private theorem selected_mgf {S : Type} (P : S → Law S) (a s : S) (F : S → Prop) {t : ℝ}
    (ht : 0 ≤ t) :
    (P s).mean (fun y => Real.exp (t*(indicator (· = a) s *
      (indicator F y - probability (P a) F)) - (t^2/8)*indicator (· = a) s)) ≤ 1 := by
  classical
  by_cases ha : s = a
  · subst s
    have hai : indicator (· = a) a = 1 := by simp [indicator]
    rw [hai]
    simp only [one_mul, mul_one]
    change (P a).mean (fun y => Real.exp (t * (indicator F y - probability (P a) F) - (t^2/8))) ≤ 1
    have h := bernoulli_mgf (P a) F ht
    calc
      (P a).mean (fun y => Real.exp (t * (indicator F y - probability (P a) F) - (t^2/8))) =
          (P a).mean (fun y => Real.exp (-((t^2/8))) *
        Real.exp (t*(indicator F y-probability (P a) F))) := by
          congr 1; funext y; rw [← Real.exp_add]; congr 1 <;> ring
      _ = _ := (P a).scale _ _
      _ ≤ Real.exp (-((t^2/8))) * Real.exp ((t^2/8)) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · simp [indicator, ha, Law.constant]

/-- Iterating the compensated one-step exponential conditional expectation.
The departure count in the exponent is the actual random count. -/
theorem centered_mgf {S : Type} (P : S → Law S) (a : S) (F : S → Prop) {t : ℝ}
    (ht : 0 ≤ t) (n : ℕ) (s : S) :
    (paths P s n).mean (fun ys => Real.exp
      (t * centered a F (probability (P a) F) s n ys - (t^2/8)*departures a s n ys)) ≤ 1 := by
  induction n generalizing s with
  | zero => simp [paths, centered, departures, Law.point]
  | succ n ih =>
    let inc := fun y => t*(indicator (· = a) s *
      (indicator F y - probability (P a) F)) - (t^2/8)*indicator (· = a) s
    let tail := fun y ys => t*centered a F (probability (P a) F) y n ys -
      (t^2/8)*departures a y n ys
    have he (y : S) (ys : Steps S n) :
        t*centered a F (probability (P a) F) s (n+1) (y,ys) -
        (t^2/8)*departures a s (n+1) (y,ys) = inc y + tail y ys := by
      dsimp [centered, departures, inc, tail]; ring
    refine le_trans ?_ (selected_mgf P a s F ht)
    apply (P s).mono
    intro y
    change (paths P y n).mean (fun ys => Real.exp _) ≤ Real.exp (inc y)
    simp_rw [he, Real.exp_add]
    rw [(paths P y n).scale]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (ih y) (Real.exp_pos (inc y)).le

/-- Self-normalized deviation for a single state row and destination subset. -/
theorem destination_tail {S : Type} (P : S → Law S) (a : S) (F : S → Prop) (s : S)
    (n : ℕ) (k r : ℝ) (hr : 0 ≤ r) (_hr' : r ≤ 1) :
    probability (paths P s n) (fun ys => r*departures a s n ys ≤
      centered a F (probability (P a) F) s n ys ∧ k ≤ departures a s n ys)
      ≤ Real.exp (-2*k*r^2) := by
  let t := 4*r
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hh := centered_mgf P a F ht n s
  have h := exponential_tail (paths P s n)
    (fun ys => r*departures a s n ys ≤ centered a F (probability (P a) F) s n ys ∧
      k ≤ departures a s n ys)
    (fun ys => t * centered a F (probability (P a) F) s n ys - (t^2/8)*departures a s n ys)
    (2*k*r^2) (fun ys (hy : _ ∧ _) => by
      have h1 := mul_le_mul_of_nonneg_left hy.1 ht
      have h2 := mul_le_mul_of_nonneg_right hy.2 (sq_nonneg r)
      dsimp [t] at *
      nlinarith) hh
  convert h using 2 <;> ring

end RestlessMatchings.Estimation.Sharp
