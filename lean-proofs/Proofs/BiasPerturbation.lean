import Statements.BiasPerturbation
import Proofs.Prediction

namespace RestlessMatchings.BiasPerturbation
open RestlessMatchings.Prediction

theorem nextLabel_oscillation {E : Type} [DecidableEq E] {S T : E → Type}
    (base : (e : E) → T e) (record : (e : E) → S e → T e)
    (h : ((e : E) → T e) → ℝ) {b : ℝ} (hh : LabelOscillation h b) (A : List E) :
    CoordinateOscillation A (fun obs => h (nextLabel base record A obs)) b := by
  induction A generalizing h with
  | nil => trivial
  | cons e es ih =>
    constructor
    · intro x y xs
      apply hh e
      intro j hj
      simp only [nextLabel, Function.update_of_ne hj]
    · intro x
      let h' := fun (z : (i : E) → T i) => h (Function.update z e (record e x))
      have hh' : LabelOscillation h' b := by
        intro i z z' hz
        apply hh i
        intro j hj
        by_cases hje : j = e
        · subst j
          simp only [Function.update_self]
        · simpa only [Function.update_of_ne hje] using hz j hj
      exact ih h' hh'

/-- Replace the independent observation factors one at a time. The cost for
edge e is its marginal TV error u(e) times the test's one-edge oscillation. -/
theorem product_mean_difference {E : Type} {S : E → Type}
    [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    (p q : (e : E) → Law (S e)) (u : E → ℝ) (he : ∀ e, TVLe (p e) (q e) (u e))
    (b : ℝ) (hb : 0 ≤ b) (A : List E) (f : Observations S A → ℝ)
    (hf : CoordinateOscillation A f b) :
    |(productLaw p A).mean f - (productLaw q A).mean f| ≤ b * (A.map u).sum := by
  induction A with
  | nil => simp [productLaw, Law.point]
  | cons e es ih =>
    let fp := fun x : S e => (productLaw p es).mean (fun xs => f (x, xs))
    let fq := fun x : S e => (productLaw q es).mean (fun xs => f (x, xs))
    have htail : |(p e).mean fp - (p e).mean fq| ≤ b * (es.map u).sum :=
      mean_close _ fp fq _ (fun x => ih _ (hf.2 x))
    have hhead := tv_test_span (p e) (q e) (he e) hb fq
      (fun x y => mean_close _ _ _ b (hf.1 x y))
    change |(p e).mean fp - (q e).mean fq| ≤ _
    calc
      _ = |((p e).mean fp - (p e).mean fq) + ((p e).mean fq - (q e).mean fq)| := by
        congr 1 <;> ring
      _ ≤ |(p e).mean fp - (p e).mean fq| + |(p e).mean fq - (q e).mean fq| :=
        abs_add_le _ _
      _ ≤ b * (es.map u).sum + b * u e := add_le_add htail hhead
      _ = _ := by simp [mul_add, add_comm]

/-- The reward plus continuation error for any bias with a single-edge bound.
Taking d = Λ Δ gives the one-step Poisson perturbation in the appendix. -/
theorem matching_score_difference {E : Type} [DecidableEq E] {S T : E → Type}
    [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    (p q : (e : E) → Law (S e)) (d : ℝ) (hd : 0 ≤ d)
    (he : ∀ e, TVLe (p e) (q e) d)
    (base : (e : E) → T e) (record : (e : E) → S e → T e)
    (h : ((e : E) → T e) → ℝ) (b : ℝ) (hb : 0 ≤ b) (hh : LabelOscillation h b)
    (r : (e : E) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (A : List E) (H : ℕ)
    (hA : A.length ≤ H) :
    |reward p r A - reward q r A| +
      |(productLaw p A).mean (fun x => h (nextLabel base record A x)) -
       (productLaw q A).mean (fun x => h (nextLabel base record A x))| ≤ H * (1 + b) * d := by
  have hprod := product_mean_difference p q (fun _ => d) he b hb A _
    (nextLabel_oscillation base record h hh A)
  have hsum (L : List E) : (L.map (fun _ => d)).sum = L.length * d := by
    induction L with
    | nil => simp
    | cons e es ih => simp [ih, add_mul, add_comm]
  rw [hsum] at hprod
  calc
    _ ≤ A.length * d + b * (A.length * d) := add_le_add (reward_difference p q r hr d he A) hprod
    _ = (A.length : ℝ) * ((1 + b) * d) := by ring
    _ ≤ (H : ℝ) * ((1 + b) * d) := by
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) (mul_nonneg (by linarith) hd)
    _ = _ := by ring

theorem componentwise_bias_perturbation : ComponentwiseBiasPerturbation := by
  intro E _ S T _ _ P Q ρ Δ ε hρ hρ' hΔ hε hεΔ hrow herr start age base record h r hh hr A H hA
  let Λ := (1 - ρ)⁻¹
  let p := fun e => predict (P e) (start e) (age e)
  let q := fun e => predict (Q e) (start e) (age e)
  have hΛ : 0 ≤ Λ := inv_nonneg.mpr (sub_nonneg.mpr hρ'.le)
  have hpq (e : E) : TVLe (p e) (q e) (Λ * ε e) :=
    prediction_power _ _ _ hρ hρ' (hε e) (contracts_of_row_diameter _ _ hρ (hrow e)) (herr e) _
  have hmax (e : E) : TVLe (p e) (q e) (Λ * Δ) := fun f hf =>
    (hpq e f hf).trans (mul_le_mul_of_nonneg_left (hεΔ e) hΛ)
  have hsum (L : List E) : (L.map (fun e => Λ * ε e)).sum = Λ * (L.map ε).sum := by
    induction L with
    | nil => simp
    | cons e es ih => simp [ih, mul_add]
  constructor
  · have hprod := product_mean_difference p q _ hpq Λ hΛ A _
        (nextLabel_oscillation base record h hh A)
    rw [hsum] at hprod
    exact hprod.trans (le_of_eq (by change Λ * (Λ * (A.map ε).sum) = Λ ^ 2 * (A.map ε).sum; ring))
  · have hs := matching_score_difference p q (Λ * Δ) (mul_nonneg hΛ hΔ) hmax base record
        h Λ hΛ hh r hr A H hA
    exact hs.trans (le_of_eq (by change H * (1 + Λ) * (Λ * Δ) = H * (Λ + Λ^2) * Δ; ring))

#print axioms componentwise_bias_perturbation

end RestlessMatchings.BiasPerturbation
