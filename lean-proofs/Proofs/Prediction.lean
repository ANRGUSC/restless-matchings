import Statements.Prediction

namespace RestlessMatchings.Prediction

private theorem mean_unit {α : Type} (μ : Law α) {f : α → ℝ} (hf : UnitTest f) :
    0 ≤ μ.mean f ∧ μ.mean f ≤ 1 := by
  constructor
  · simpa only [μ.constant] using μ.mono (fun _ => 0) f (fun x => (hf x).1)
  · simpa only [μ.constant] using μ.mono f (fun _ => 1) (fun x => (hf x).2)

private theorem mean_close {α : Type} (μ : Law α) (f g : α → ℝ) (d : ℝ)
    (h : ∀ x, |f x - g x| ≤ d) : |μ.mean f - μ.mean g| ≤ d := by
  have upper (u v : α → ℝ) (huv : ∀ x, u x ≤ v x + d) : μ.mean u ≤ μ.mean v + d := by
    simpa only [μ.add, μ.constant] using μ.mono u (fun x => v x + d) huv
  apply abs_le.mpr
  constructor
  · have h' := upper g f (fun x => by have := (abs_le.mp (h x)).1; linarith)
    linarith
  · have h' := upper f g (fun x => by have := (abs_le.mp (h x)).2; linarith)
    linarith

private theorem tv_triangle {α : Type} {μ ν ξ : Law α} {a b : ℝ}
    (h : TVLe μ ν a) (h' : TVLe ν ξ b) : TVLe μ ξ (a + b) := by
  intro f hf
  calc
    |μ.mean f - ξ.mean f| = |(μ.mean f - ν.mean f) + (ν.mean f - ξ.mean f)| := by
      congr 1 <;> ring
    _ ≤ |μ.mean f - ν.mean f| + |ν.mean f - ξ.mean f| := abs_add_le _ _
    _ ≤ a + b := add_le_add (h f hf) (h' f hf)

private theorem row_change {α β : Type} (μ : Law α) {P Q : α → Law β}
    {Δ : ℝ} (h : ∀ x, TVLe (P x) (Q x) Δ) : TVLe (μ.bind P) (μ.bind Q) Δ := by
  intro f hf
  exact mean_close μ _ _ Δ (fun x => h x f hf)

/-- Predictive laws from any common initial law have a horizon-uniform TV bound. -/
theorem prediction_power {α : Type} (P Q : α → Law α) (μ : Law α)
    {ρ Δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hΔ : 0 ≤ Δ)
    (hc : Contracts Q ρ) (hr : ∀ x, TVLe (P x) (Q x) Δ) (n : ℕ) :
    TVLe (predict P μ n) (predict Q μ n) ((1 - ρ)⁻¹ * Δ) := by
  have hpos : 0 < 1 - ρ := sub_pos.mpr hρ'
  induction n with
  | zero =>
    intro f _
    simpa only [predict, sub_self, abs_zero] using
      (show (0 : ℝ) ≤ (1 - ρ)⁻¹ * Δ from mul_nonneg (inv_nonneg.mpr hpos.le) hΔ)
  | succ n ih =>
    have h := tv_triangle (row_change (predict P μ n) hr) (hc _ _ _ ih)
    have identity : Δ + ρ * ((1 - ρ)⁻¹ * Δ) = (1 - ρ)⁻¹ * Δ := by
      field_simp [ne_of_gt hpos] <;> ring
    rw [identity] at h
    exact h

/-- Applying a deterministic label-update map contracts finite-law TV. -/
theorem tv_map {α β : Type} {μ ν : Law α} {d : ℝ} (h : TVLe μ ν d) (g : α → β) :
    TVLe (μ.map g) (ν.map g) d := by
  intro f hf
  exact h (fun x => f (g x)) (fun x => hf (g x))

/-- Tensorization of independent, possibly heterogeneous edge observations. -/
theorem tv_product {E : Type} {S : E → Type} (p q : (e : E) → Law (S e))
    (d : ℝ) (he : ∀ e, TVLe (p e) (q e) d) (A : List E) :
    TVLe (productLaw p A) (productLaw q A) (A.length * d) := by
  induction A with
  | nil =>
    intro f _
    simp [productLaw, Law.point]
  | cons e es ih =>
    intro f hf
    let fp := fun x : S e => (productLaw p es).mean (fun xs => f (x, xs))
    let fq := fun x : S e => (productLaw q es).mean (fun xs => f (x, xs))
    have hfq : UnitTest fq := fun x => mean_unit _ (fun xs => hf (x, xs))
    have htail : |(p e).mean fp - (p e).mean fq| ≤ es.length * d :=
      mean_close _ fp fq _ (fun x => ih (fun xs => f (x, xs)) (fun xs => hf (x, xs)))
    have hhead := he e fq hfq
    change |(p e).mean fp - (q e).mean fq| ≤ ((e :: es).length : ℝ) * d
    calc
      _ = |((p e).mean fp - (p e).mean fq) + ((p e).mean fq - (q e).mean fq)| := by
        congr 1 <;> ring
      _ ≤ |(p e).mean fp - (p e).mean fq| + |(p e).mean fq - (q e).mean fq| :=
        abs_add_le _ _
      _ ≤ es.length * d + d := add_le_add htail hhead
      _ = _ := by simp [add_mul]

theorem reward_difference {E : Type} {S : E → Type} (p q : (e : E) → Law (S e))
    (r : (e : E) → S e → ℝ) (hr : ∀ e, UnitTest (r e))
    (d : ℝ) (he : ∀ e, TVLe (p e) (q e) d) (A : List E) :
    |reward p r A - reward q r A| ≤ A.length * d := by
  induction A with
  | nil => simp [reward]
  | cons e es ih =>
    calc
      _ = |((p e).mean (r e) - (q e).mean (r e)) + (reward p r es - reward q r es)| := by
        simp only [reward, List.map_cons, List.sum_cons]
        congr 1 <;> ring
      _ ≤ |(p e).mean (r e) - (q e).mean (r e)| + |reward p r es - reward q r es| :=
        abs_add_le _ _
      _ ≤ d + es.length * d := add_le_add (he e _ (hr e)) ih
      _ = _ := by simp [add_mul, add_comm]

/-- Lemma "Prediction and matching tensorization" (`lem:tensor`). -/
theorem prediction_and_matching : PredictionAndMatching := by
  intro E S _ P Q ρ Δ hρ hρ' hΔ hc he
  constructor
  · intro e x d
    exact prediction_power _ _ _ hρ hρ' hΔ (hc e) (he e) d
  · intro start age r hr A Z update
    let p := fun e => predict (P e) (start e) (age e)
    let q := fun e => predict (Q e) (start e) (age e)
    have hpq (e : E) : TVLe (p e) (q e) ((1 - ρ)⁻¹ * Δ) :=
      prediction_power _ _ _ hρ hρ' hΔ (hc e) (he e) _
    exact ⟨reward_difference p q r hr _ hpq A, tv_map (tv_product p q _ hpq A) update⟩

end RestlessMatchings.Prediction
