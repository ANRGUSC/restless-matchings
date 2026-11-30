import Statements.Estimation
import Proofs.Prediction
import Mathlib.Analysis.Complex.ExponentialBounds

namespace RestlessMatchings.Estimation
open RestlessMatchings.Prediction

theorem indicator_unit {S : Type} (F : S → Prop) : UnitTest (indicator F) := by
  classical
  intro x
  by_cases h : F x <;> simp [indicator, h]

/-- A finite-law exponential tail bound obtained by pointwise comparison. -/
theorem exponential_tail {S : Type} (μ : Law S) (F : S → Prop) (X : S → ℝ) (a : ℝ)
    (h : ∀ s, F s → a ≤ X s) (hmgf : μ.mean (fun s => Real.exp (X s)) ≤ 1) :
    probability μ F ≤ Real.exp (-a) := by
  classical
  have hp (s : S) : indicator F s ≤ Real.exp (-a) * Real.exp (X s) := by
    rw [← Real.exp_add]
    by_cases hs : F s
    · simp only [indicator, if_pos hs]
      exact Real.one_le_exp (by linarith [h s hs])
    · simp only [indicator, if_neg hs]
      exact (Real.exp_pos _).le
  calc
    _ ≤ μ.mean (fun s => Real.exp (-a) * Real.exp (X s)) := μ.mono _ _ hp
    _ = _ := μ.scale _ _
    _ ≤ Real.exp (-a) * 1 := mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = _ := mul_one _

private theorem exp_quadratic {t : ℝ} (ht : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + 2*t^2 := by
  have hden : 0 < 1 - t := by linarith
  have hp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hp
  calc
    Real.exp t ≤ 1 / (1 - t) := (le_div_iff₀ hden).mpr (by linarith)
    _ ≤ 1+t+2*t^2 := (div_le_iff₀ hden).mpr (by
      have h := mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t by linarith)
      nlinarith)

/-- A bounded, centered Bernoulli variable has an exponential moment of
at most exp(2λ²) for 0 ≤ λ ≤ 1/2. The loose numerical constant suffices. -/
theorem bernoulli_mgf {S : Type} (μ : Law S) (F : S → Prop) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    μ.mean (fun y => Real.exp (t * (indicator F y - probability μ F))) ≤ Real.exp (2*t^2) := by
  let p := probability μ F
  have hp : 0 ≤ p ∧ p ≤ 1 := mean_unit _ (indicator_unit F)
  have hc : μ.mean (fun y => indicator F y - p) = 0 := by
    simp only [sub_eq_add_neg, μ.add, μ.constant, p, probability, add_neg_cancel]
  have hquad (y : S) :
      Real.exp (t*(indicator F y-p)) ≤ t*(indicator F y-p) + (1 + 2*t^2) := by
    have hi := indicator_unit F y
    have h1 : -1 ≤ indicator F y - p := by linarith
    have h2 : indicator F y - p ≤ 1 := by linarith
    have hl := mul_le_mul_of_nonneg_left h1 ht
    have hu := mul_le_mul_of_nonneg_left h2 ht
    let z := t * (indicator F y-p)
    have hz : -t ≤ z ∧ z ≤ t := by dsimp [z]; constructor <;> linarith
    have he := exp_quadratic (t := z) (hz.2.trans ht')
    have hs := mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ t+z by linarith [hz.1])
    change Real.exp z ≤ z + (1 + 2*t^2)
    nlinarith
  calc
    _ ≤ μ.mean (fun y => t * (indicator F y-p) + (1 + 2*t^2)) := μ.mono _ _ hquad
    _ = 1 + 2*t^2 := by rw [μ.add, μ.scale, hc, μ.constant]; ring
    _ ≤ Real.exp (2*t^2) := by linarith [Real.add_one_le_exp (2*t^2)]

private theorem selected_mgf {S : Type} (P : S → Law S) (a s : S) (F : S → Prop) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (P s).mean (fun y => Real.exp (t*(indicator (· = a) s *
      (indicator F y - probability (P a) F)) - 2*t^2*indicator (· = a) s)) ≤ 1 := by
  classical
  by_cases ha : s = a
  · subst s
    have hai : indicator (· = a) a = 1 := by simp [indicator]
    rw [hai]
    simp only [one_mul, mul_one]
    change (P a).mean (fun y => Real.exp (t * (indicator F y - probability (P a) F) - 2*t^2)) ≤ 1
    have h := bernoulli_mgf (P a) F ht ht'
    calc
      (P a).mean (fun y => Real.exp (t * (indicator F y - probability (P a) F) - 2*t^2)) =
          (P a).mean (fun y => Real.exp (-(2*t^2)) *
        Real.exp (t*(indicator F y-probability (P a) F))) := by
          congr 1; funext y; rw [← Real.exp_add]; congr 1 <;> ring
      _ = _ := (P a).scale _ _
      _ ≤ Real.exp (-(2*t^2)) * Real.exp (2*t^2) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · simp [indicator, ha, Law.constant]

/-- Iterating the compensated one-step exponential conditional expectation.
The departure count in the exponent is the actual random count. -/
theorem centered_mgf {S : Type} (P : S → Law S) (a : S) (F : S → Prop) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (n : ℕ) (s : S) :
    (paths P s n).mean (fun ys => Real.exp
      (t * centered a F (probability (P a) F) s n ys - 2*t^2*departures a s n ys)) ≤ 1 := by
  induction n generalizing s with
  | zero => simp [paths, centered, departures, Law.point]
  | succ n ih =>
    let inc := fun y => t*(indicator (· = a) s *
      (indicator F y - probability (P a) F)) - 2*t^2*indicator (· = a) s
    let tail := fun y ys => t*centered a F (probability (P a) F) y n ys -
      2*t^2*departures a y n ys
    have he (y : S) (ys : Steps S n) :
        t*centered a F (probability (P a) F) s (n+1) (y,ys) -
        2*t^2*departures a s (n+1) (y,ys) = inc y + tail y ys := by
      dsimp [centered, departures, inc, tail]; ring
    refine le_trans ?_ (selected_mgf P a s F ht ht')
    apply (P s).mono
    intro y
    change (paths P y n).mean (fun ys => Real.exp _) ≤ Real.exp (inc y)
    simp_rw [he, Real.exp_add]
    rw [(paths P y n).scale]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (ih y) (Real.exp_pos (inc y)).le

/-- Self-normalized deviation for a single state row and destination subset. -/
theorem destination_tail {S : Type} (P : S → Law S) (a : S) (F : S → Prop) (s : S)
    (n : ℕ) (k r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    probability (paths P s n) (fun ys => r*departures a s n ys ≤
      centered a F (probability (P a) F) s n ys ∧ k ≤ departures a s n ys)
      ≤ Real.exp (-k*r^2/8) := by
  let t := r/4
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht' : t ≤ 1/2 := by dsimp [t]; linarith
  have hh := centered_mgf P a F ht ht' n s
  have h := exponential_tail (paths P s n)
    (fun ys => r*departures a s n ys ≤ centered a F (probability (P a) F) s n ys ∧
      k ≤ departures a s n ys)
    (fun ys => t * centered a F (probability (P a) F) s n ys - 2*t^2*departures a s n ys)
    (k*r^2/8) (fun ys (hy : _ ∧ _) => by
      have h1 := mul_le_mul_of_nonneg_left hy.1 ht
      have h2 := mul_le_mul_of_nonneg_right hy.2 (sq_nonneg r)
      dsimp [t] at *
      nlinarith) hh
  convert h using 2 <;> ring

private theorem visit_one_step {S : Type} (μ : Law S) (a : S) (p₀ : ℝ)
    (hp : p₀ ≤ probability μ (· = a)) :
    μ.mean (fun y => Real.exp (-indicator (· = a) y)) ≤ Real.exp (-5*p₀/8) := by
  classical
  let p := probability μ (· = a)
  have hn : 0 ≤ p := (mean_unit _ (indicator_unit (· = a))).1
  have he : Real.exp (-1) ≤ 3/8 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos 1)).mpr
    linarith [Real.exp_one_gt_d9]
  have hpoint : (fun y => Real.exp (-indicator (· = a) y)) =
      fun y => 1 + (Real.exp (-1) - 1) * indicator (· = a) y := by
    funext y
    by_cases h : y = a <;> simp [indicator, h] <;> ring
  calc
    μ.mean (fun y => Real.exp (-indicator (· = a) y)) =
      1 + (Real.exp (-1) - 1) * p := by rw [hpoint, μ.add, μ.constant, μ.scale]; rfl
    _ ≤ 1 + (-5/8)*p := add_le_add (le_refl 1)
      (mul_le_mul_of_nonneg_right (by linarith) hn)
    _ ≤ 1 + (-5*p₀/8) := by change p₀ ≤ p at hp; linarith
    _ ≤ Real.exp (-5*p₀/8) := by linarith [Real.add_one_le_exp (-5*p₀/8)]

/-- With n+1 origins, the last n have conditional visit probability at least p₀. -/
theorem departure_mgf {S : Type} (P : S → Law S) (a : S) (p₀ : ℝ)
    (hp : ∀ x, p₀ ≤ probability (P x) (· = a)) (n : ℕ) (s : S) :
    (paths P s (n+1)).mean (fun ys => Real.exp (-departures a s (n+1) ys)) ≤
      Real.exp (-indicator (· = a) s) * Real.exp (-5*p₀*n/8) := by
  induction n generalizing s with
  | zero =>
    simp [paths, departures, Law.bind, Law.point, Law.map, Law.constant]
  | succ n ih =>
    let c := Real.exp (-indicator (· = a) s) * Real.exp (-5*p₀*n/8)
    have hc : 0 ≤ c := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hstep (y : S) :
        (paths P y (n+1)).mean (fun ys => Real.exp (-departures a s (n+1+1) (y,ys))) ≤
          c * Real.exp (-indicator (· = a) y) := by
      calc
        (paths P y (n+1)).mean (fun ys => Real.exp (-departures a s (n+1+1) (y,ys))) =
            Real.exp (-indicator (· = a) s) *
            (paths P y (n+1)).mean (fun ys => Real.exp (-departures a y (n+1) ys)) := by
              simp_rw [departures, neg_add, Real.exp_add]
              rw [(paths P y (n+1)).scale]
        _ ≤ Real.exp (-indicator (· = a) s) *
            (Real.exp (-indicator (· = a) y) * Real.exp (-5*p₀*n/8)) :=
              mul_le_mul_of_nonneg_left (ih y) (Real.exp_pos _).le
        _ = c * Real.exp (-indicator (· = a) y) := by dsimp [c]; ring
    calc
      _ ≤ (P s).mean (fun y => c * Real.exp (-indicator (· = a) y)) := (P s).mono _ _ hstep
      _ = _ := (P s).scale _ _
      _ ≤ c * Real.exp (-5*p₀/8) := mul_le_mul_of_nonneg_left (visit_one_step _ a p₀ (hp s)) hc
      _ = Real.exp (-indicator (· = a) s) * Real.exp (-5*p₀*(n+1 : ℕ)/8) := by
        dsimp only [c]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring

theorem departure_tail {S : Type} (P : S → Law S) (a : S) (p₀ : ℝ)
    (hp : ∀ x, p₀ ≤ probability (P x) (· = a)) (n : ℕ) (s : S) :
    probability (paths P s (n+1)) (fun ys => departures a s (n+1) ys < p₀*n/2) ≤
      Real.exp (-p₀*n/8) := by
  let N := departures a s (n+1)
  let μ := paths P s (n+1)
  let c := 5*p₀*n/8
  have he : Real.exp (-indicator (· = a) s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((indicator_unit (· = a)) s).1)
  have hm : μ.mean (fun ys => Real.exp (c - N ys)) ≤ 1 := by
    simp_rw [sub_eq_add_neg, Real.exp_add]
    rw [μ.scale]
    have h := (departure_mgf P a p₀ hp n s).trans
      (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    simp only [one_mul] at h
    calc
      _ ≤ Real.exp c * Real.exp (-5*p₀*n/8) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; convert Real.exp_zero using 2; dsimp [c]; ring
  have h := exponential_tail μ (fun ys => N ys < p₀*n/2) (fun ys => c - N ys)
    (p₀*n/8) (fun ys hy => by dsimp only [c]; linarith) hm
  convert h using 2 <;> ring

theorem row_concentration : RowConcentration := by
  intro S P s a F p₀ _ hp n k r _ hr hr'
  exact ⟨departure_tail P a p₀ hp n s, destination_tail P a F s _ k r hr hr'⟩

#print axioms row_concentration

end RestlessMatchings.Estimation
