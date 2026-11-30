import Statements.Span
import Proofs.BiasPerturbation

namespace RestlessMatchings.Span
open Prediction BiasPerturbation

variable {E : Type} {S T : E → Type}

theorem close_one (m : Model E S T) (i : E) (x y : T i) : Close m i x y 1 := by
  intro k f hf
  have hx := mean_unit (m.law i ((m.age i)^[k] x)) hf
  have hy := mean_unit (m.law i ((m.age i)^[k] y)) hf
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem aged_close (m : Model E S T) {i : E} {x y : T i} {d : ℝ}
    (h : Close m i x y d) : Close m i (m.age i x) (m.age i y) d := fun k => by
  simpa only [Function.iterate_succ_apply] using h (k+1)

variable [DecidableEq E]

private theorem label_equal (base base' : Label T) (rec : (e : E) → S e → T e)
    (A : List E) (i : E) (h : i ∈ A ∨ base i = base' i) (xs : Observations S A) :
    nextLabel base rec A xs i = nextLabel base' rec A xs i := by
  induction A with
  | nil => exact h.resolve_left (by simp)
  | cons e es ih =>
    rcases xs with ⟨x,xs⟩
    by_cases he : i = e
    · subst i
      simp [nextLabel]
    · simp only [nextLabel, Function.update_of_ne he]
      apply ih _ xs
      simpa only [List.mem_cons, he, false_or] using h

private theorem label_untouched (base : Label T) (rec : (e : E) → S e → T e)
    (A : List E) (i : E) (h : i ∉ A) (xs : Observations S A) :
    nextLabel base rec A xs i = base i := by
  induction A with
  | nil => rfl
  | cons e es ih =>
    rcases xs with ⟨x,xs⟩
    simp only [List.mem_cons, not_or] at h
    simpa only [nextLabel, Function.update_of_ne h.1] using ih h.2 xs

/-- Only fresh records appear when two observation vectors differ in one coordinate. -/
private theorem recorded_oscillation (base : Label T) (rec : (e : E) → S e → T e)
    (h : Label T → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (osc : ∀ e (z : Label T) x y,
      |h (Function.update z e (rec e x)) - h (Function.update z e (rec e y))| ≤ b)
    (A : List E) : CoordinateOscillation A (fun xs => h (nextLabel base rec A xs)) b := by
  induction A generalizing h with
  | nil => trivial
  | cons e es ih =>
    constructor
    · intro x y xs
      exact osc e _ x y
    · intro x
      apply ih (fun z => h (Function.update z e (rec e x)))
      intro j z y y'
      by_cases hj : j = e
      · subst j
        simpa using hb
      · simpa only [Function.update_comm hj] using osc j (Function.update z e (rec e x)) y y'

private theorem weight_sum (A : List E) (hn : A.Nodup) (i : E) (d : ℝ) :
    (A.map (fun j => if j = i then d else 0)).sum = if i ∈ A then d else 0 := by
  induction A with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hnj,htail⟩ := List.nodup_cons.mp hn
    by_cases hj : j = i
    · subst j
      simp [ih htail, hnj]
    · simp [ih htail, hj, Ne.symm hj]

private theorem reward_one (m : Model E S T) (z z' : Label T) (i : E) (d : ℝ)
    (hz : ∀ j, j ≠ i → z j = z' j) (hc : Close m i (z i) (z' i) d)
    (A : List E) :
    |reward (fun j => m.law j (z j)) m.utility A -
      reward (fun j => m.law j (z' j)) m.utility A| ≤
      (A.map (fun j => if j = i then d else 0)).sum := by
  induction A with
  | nil => simp [reward]
  | cons j es ih =>
    have head : |(m.law j (z j)).mean (m.utility j) - (m.law j (z' j)).mean (m.utility j)| ≤
        if j = i then d else 0 := by
      by_cases hj : j = i
      · subst j
        simpa using hc 0 (m.utility i) (m.bounded i)
      · simp [hz j hj, hj]
    simp only [reward, List.map_cons, List.sum_cons] at ih ⊢
    calc
      _ = |((m.law j (z j)).mean (m.utility j) - (m.law j (z' j)).mean (m.utility j)) +
        (reward (fun j => m.law j (z j)) m.utility es -
         reward (fun j => m.law j (z' j)) m.utility es)| := by unfold reward; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add head ih)

variable [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

private theorem action_lipschitz {A : Type} (m : Model E S T) (edges : A → List E)
    (a : A) (hn : (edges a).Nodup) {ρ γ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (reset : ResetBound m ρ)
    {h : Label T → ℝ} (lip : Lipschitz m h (1-ρ)⁻¹) :
    Lipschitz m (fun z => (process m edges).reward z a + γ * ((process m edges).next z a).mean h)
      (1-ρ)⁻¹ := by
  intro i z z' d hd hz hc
  let L := (1-ρ)⁻¹
  have hL : 0 ≤ L := inv_nonneg.mpr (sub_nonneg.mpr hr'.le)
  let p := fun j => m.law j (z j)
  let q := fun j => m.law j (z' j)
  let b := fun j => m.age j (z j)
  let b' := fun j => m.age j (z' j)
  let es := edges a
  let f := fun xs => h (nextLabel b m.record es xs)
  let g := fun xs => h (nextLabel b' m.record es xs)
  let u := fun j : E => if j = i then d else 0
  have huv (j : E) : TVLe (p j) (q j) (u j) := by
    by_cases hj : j = i
    · subst j
      simpa [p,q,u] using hc 0
    · intro t _
      simp [p,q,u,hz j hj,hj]
  have osc : CoordinateOscillation es f (L*ρ) := by
    apply recorded_oscillation b m.record h (L*ρ) (mul_nonneg hL hr)
    intro j w x y
    apply lip j _ _ ρ hr
    · intro k hk
      simp [Function.update_of_ne hk]
    · simpa using reset j x y
  have pred := product_mean_difference p q u huv (L*ρ) (mul_nonneg hL hr) es f osc
  have rew := reward_one m z z' i d hz hc es
  have hu : (es.map u).sum = if i ∈ es then d else 0 := weight_sum es hn i d
  change |reward p m.utility es - reward q m.utility es| ≤ (es.map u).sum at rew
  rw [hu] at pred rew
  have base (xs : Observations S es) : |f xs-g xs| ≤ if i ∈ es then 0 else L*d := by
    have hoff (j : E) (hj : j ≠ i) :
        nextLabel b m.record es xs j = nextLabel b' m.record es xs j :=
      label_equal b b' m.record es j (Or.inr (congrArg (m.age j) (hz j hj))) xs
    by_cases hi : i ∈ es
    · have heq : nextLabel b m.record es xs = nextLabel b' m.record es xs := by
        funext j
        by_cases hj : j = i
        · subst j
          exact label_equal _ _ _ _ _ (Or.inl hi) _
        · exact hoff j hj
      simp [f,g,heq,hi]
    · rw [if_neg hi]
      apply lip i _ _ d hd hoff
      rw [label_untouched _ _ _ _ hi, label_untouched _ _ _ _ hi]
      exact aged_close m hc
  have br := mean_close (productLaw q es) f g _ base
  have ct := (abs_sub_le ((productLaw p es).mean f) ((productLaw q es).mean f)
      ((productLaw q es).mean g)).trans (add_le_add pred br)
  change |(reward p m.utility es + γ * (productLaw p es).mean f) -
    (reward q m.utility es + γ * (productLaw q es).mean g)| ≤ L*d
  rw [show (reward p m.utility es + γ * (productLaw p es).mean f) -
    (reward q m.utility es + γ * (productLaw q es).mean g) =
    (reward p m.utility es - reward q m.utility es) +
    γ * ((productLaw p es).mean f - (productLaw q es).mean g) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hg]
  apply (add_le_add rew ((mul_le_mul_of_nonneg_left ct hg))).trans
  by_cases hi : i ∈ es
  · simp only [if_pos hi, add_zero]
    have ident : 1 + L*ρ = L := by
      dsimp [L]
      field_simp [ne_of_gt (sub_pos.mpr hr')] <;> ring
    calc
      d + γ * (L * ρ * d) ≤ d + 1 * (L * ρ * d) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hg' (mul_nonneg (mul_nonneg hL hr) hd))
      _ = (1+L*ρ)*d := by ring
      _ = _ := by rw [ident]
  · simpa [hi] using mul_le_mul_of_nonneg_right hg' (mul_nonneg hL hd)

theorem global_span [Fintype E] (m : Model E S T) {h : Label T → ℝ} {L : ℝ}
    (lip : Lipschitz m h L) (z z' : Label T) : |h z - h z'| ≤ Fintype.card E * L := by
  let mix := fun (s : Finset E) (j : E) => if j ∈ s then z' j else z j
  have bound (s : Finset E) : |h z - h (mix s)| ≤ s.card * L := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have loc : |h (mix s) - h (mix (insert i s))| ≤ L * 1 := by
        apply lip i _ _ 1 zero_le_one
        · intro j hj
          simp [mix, hj]
        · exact close_one _ _ _ _
      calc
        _ ≤ |h z - h (mix s)| + |h (mix s) - h (mix (insert i s))| := abs_sub_le _ _ _
        _ ≤ s.card * L + L*1 := add_le_add ih loc
        _ = _ := by rw [Finset.card_insert_of_notMem hi]; push_cast; ring
  simpa [mix] using bound Finset.univ

theorem finiteValueSpan : FiniteValueSpan := by
  intro E _ _ S T _ _ A _ _ m edges ρ γ hr hr' hg hg' reset nodup n
  have Lnon : 0 ≤ (1-ρ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr'.le)
  have bound (k : ℕ) : Lipschitz m (value m edges γ k) (1-ρ)⁻¹ := by
    induction k with
    | zero =>
      intro i z z' d hd _ _
      simpa [value] using mul_nonneg Lnon hd
    | succ k ih =>
      intro i z z' d hd hz hc
      let score := fun (w : Label T) (a : A) => (process m edges).reward w a +
        γ * ((process m edges).next w a).mean (value m edges γ k)
      have loc (a : A) : |score z a-score z' a| ≤ (1-ρ)⁻¹*d :=
        action_lipschitz m edges a (nodup a) hr hr' hg hg' reset ih i z z' d hd hz hc
      have upper (x y : Label T) (hxy : ∀ a, score x a ≤ score y a + (1-ρ)⁻¹*d) :
          step m edges γ (value m edges γ k) x ≤ step m edges γ (value m edges γ k) y + (1-ρ)⁻¹*d := by
        apply Finset.sup'_le
        intro a _
        exact (hxy a).trans (add_le_add (Finset.le_sup' (score y) (Finset.mem_univ a)) (le_refl _))
      have xy := upper z z' (fun a => by linarith [(abs_le.mp (loc a)).2])
      have yx := upper z' z (fun a => by linarith [(abs_le.mp (loc a)).1])
      change |step m edges γ (value m edges γ k) z - step m edges γ (value m edges γ k) z'| ≤ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨bound n, global_span m (bound n)⟩

#print axioms finiteValueSpan
end RestlessMatchings.Span
