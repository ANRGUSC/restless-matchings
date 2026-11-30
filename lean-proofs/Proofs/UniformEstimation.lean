import Statements.UniformEstimation
import Proofs.Estimation
import Mathlib.Data.Fintype.Powerset

namespace RestlessMatchings.Estimation
open RestlessMatchings.Prediction
open scoped BigOperators

private theorem mean_sum {Ω I : Type} [Fintype I] (μ : Law Ω) (f : I → Ω → ℝ) :
    μ.mean (fun ω => ∑ i, f i ω) = ∑ i, μ.mean (f i) := by
  classical
  have aux (s : Finset I) : μ.mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, μ.mean (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [μ.constant]
    | @insert i s hi ih => simp only [Finset.sum_insert hi, μ.add, ih]
  exact aux Finset.univ

/-- On a finite space, setwise TV as used for estimation is exactly the
bounded-test TV used by the prediction and planning proofs. -/
theorem tv_iff_subsets {S : Type} [Fintype S] [DecidableEq S] (μ ν : Law S) (d : ℝ) :
    TVLe μ ν d ↔ ∀ F : Finset S, |probability μ (· ∈ F) - probability ν (· ∈ F)| ≤ d := by
  classical
  constructor
  · exact fun h F => h _ (indicator_unit (· ∈ F))
  · intro h f hf
    let weight := fun (p : Law S) (x : S) => probability p (· = x)
    have expand (p : Law S) (g : S → ℝ) : p.mean g = ∑ x, g x * weight p x := by
      have reconstruct : g = fun y => ∑ x : S, g x * indicator (· = x) y := by
        funext y
        simp [indicator, mul_ite]
      calc
        p.mean g = p.mean (fun y => ∑ x : S, g x * indicator (· = x) y) := congrArg p.mean reconstruct
        _ = _ := (mean_sum p (fun x y => g x * indicator (· = x) y)).trans
          (by simp only [p.scale, weight, probability])
    have diff (p q : Law S) (g : S → ℝ) :
        p.mean g - q.mean g = ∑ x, (weight p x - weight q x)*g x := by
      rw [expand, expand q, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    have upper (p q : Law S) (hs : ∀ F : Finset S,
        probability p (· ∈ F) - probability q (· ∈ F) ≤ d) : p.mean f - q.mean f ≤ d := by
      let F := Finset.univ.filter (fun x => 0 ≤ weight p x - weight q x)
      calc
        p.mean f - q.mean f = _ := diff p q f
        _ ≤ ∑ x, (weight p x-weight q x)*indicator (· ∈ F) x := by
          apply Finset.sum_le_sum
          intro x _
          by_cases hx : 0 ≤ weight p x - weight q x
          · have hm : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
            simp only [indicator, if_pos hm, mul_one]
            simpa using mul_le_mul_of_nonneg_left (hf x).2 hx
          · have hm : x ∉ F := fun hm => hx (Finset.mem_filter.mp hm).2
            simp only [indicator, if_neg hm, mul_zero]
            exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) (hf x).1
        _ = probability p (· ∈ F)-probability q (· ∈ F) := (diff p q _).symm
        _ ≤ d := hs F
    apply abs_le.mpr
    constructor
    · have hl := upper ν μ (fun F => by linarith [(abs_le.mp (h F)).1])
      linarith
    · exact upper μ ν (fun F => (abs_le.mp (h F)).2)

private theorem prob_mono {Ω : Type} (μ : Law Ω) {A B : Ω → Prop} (h : ∀ x, A x → B x) :
    probability μ A ≤ probability μ B := by
  classical
  apply μ.mono
  intro x
  by_cases hA : A x
  · simp [indicator, hA, h x hA]
  · simpa [indicator, hA] using (indicator_unit B x).1

private theorem prob_or {Ω : Type} (μ : Law Ω) (A B : Ω → Prop) :
    probability μ (fun x => A x ∨ B x) ≤ probability μ A + probability μ B := by
  classical
  rw [probability, probability, probability, ← μ.add]
  apply μ.mono
  intro x
  by_cases ha : A x <;> by_cases hb : B x <;> simp [indicator, ha, hb]

private theorem prob_union {Ω I : Type} [Fintype I] (μ : Law Ω) (A : I → Ω → Prop) :
    probability μ (fun x => ∃ i, A i x) ≤ ∑ i, probability μ (A i) := by
  classical
  have aux (L : Finset I) :
      probability μ (fun x => ∃ i ∈ L, A i x) ≤ ∑ i ∈ L, probability μ (A i) := by
    induction L using Finset.induction_on with
    | empty =>
      have hzero : indicator (fun _ : Ω => False) = fun _ => (0 : ℝ) := by
        funext x
        simp [indicator]
      simp [probability, hzero, μ.constant]
    | @insert i L h ih =>
      rw [Finset.sum_insert h]
      refine (prob_mono μ (B := fun x => A i x ∨ ∃ j ∈ L, A j x) ?_).trans
        ((prob_or μ _ _).trans (add_le_add (le_refl _) ih))
      rintro x ⟨j,hj,hA⟩
      rcases Finset.mem_insert.mp hj with rfl | hL
      · exact Or.inl hA
      · exact Or.inr ⟨j,hL,hA⟩
  simpa using aux Finset.univ

private theorem centered_linear {S : Type} (a : S) (F : S → Prop) (p : ℝ)
    (q : ℕ) (s : S) (ys : Steps S q) :
    centered a F p s q ys = centered a F 0 s q ys - p * departures a s q ys := by
  induction q generalizing s with
  | zero => simp [centered, departures]
  | succ q ih =>
    rcases ys with ⟨y,ys⟩
    simp only [centered, departures]
    rw [ih y ys]
    ring

private theorem ind_compl {S : Type} (F : S → Prop) (y : S) :
    indicator (fun x => ¬ F x) y = 1 - indicator F y := by
  classical
  by_cases h : F y <;> simp [indicator, h]

private theorem prob_compl {S : Type} (μ : Law S) (F : S → Prop) :
    probability μ (fun x => ¬ F x) = 1 - probability μ F := by
  change μ.mean (fun y => indicator (fun x => ¬ F x) y) = _
  simp_rw [ind_compl]
  have h : (fun y => 1-indicator F y) = fun y => 1 + (-1) * indicator F y := by
    funext y; ring
  rw [h, μ.add, μ.constant, μ.scale]
  change 1 + -1 * μ.mean (indicator F) = 1 - μ.mean (indicator F)
  ring

private theorem centered_compl {S : Type} (a : S) (F : S → Prop) (p : ℝ)
    (q : ℕ) (s : S) (ys : Steps S q) :
    centered a (fun x => ¬ F x) (1-p) s q ys = -centered a F p s q ys := by
  induction q generalizing s with
  | zero => simp [centered]
  | succ q ih =>
    rcases ys with ⟨y,ys⟩
    simp only [centered, ind_compl, ih]
    ring

private theorem empirical_identity {S : Type} (a : S) (F : S → Prop) (p : ℝ)
    (s : S) (q : ℕ) (ys : Steps S q) (h : 0 < departures a s q ys) :
    departures a s q ys * (empirical a F s q ys - p) = centered a F p s q ys := by
  rw [centered_linear a F p, empirical, if_neg h.ne']
  field_simp [h.ne'] <;> ring

private theorem deviation_tail {S : Type} (P : S → Law S) (s a : S) (F : S → Prop)
    (q : ℕ) (k r : ℝ) (hk : 0 < k) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    probability (paths P s q) (fun ys => k ≤ departures a s q ys ∧
      r < |empirical a F s q ys - probability (P a) F|) ≤ 2 * Real.exp (-k*r^2/8) := by
  let μ := paths P s q
  let N := departures a s q
  let M := centered a F (probability (P a) F) s q
  let G := fun y => ¬ F y
  let W := centered a G (probability (P a) G) s q
  let A := fun ys => r*N ys ≤ M ys ∧ k ≤ N ys
  let B := fun ys => r*N ys ≤ W ys ∧ k ≤ N ys
  have hmono (ys : Steps S q) (hy : k ≤ N ys ∧ r < |empirical a F s q ys - probability (P a) F|) :
      A ys ∨ B ys := by
    have hN : 0 < N ys := hk.trans_le hy.1
    have hM := empirical_identity a F (probability (P a) F) s q ys hN
    change N ys * _ = M ys at hM
    have hW : W ys = -M ys := by
      dsimp only [W,G,M]
      rw [prob_compl, centered_compl]
    have hd := hy.2
    by_cases hsign : 0 ≤ empirical a F s q ys - probability (P a) F
    · rw [abs_of_nonneg hsign] at hd
      left
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hd.le hN.le],hy.1⟩
    · rw [abs_of_neg (lt_of_not_ge hsign)] at hd
      right
      exact ⟨by rw [hW]; nlinarith [mul_le_mul_of_nonneg_left hd.le hN.le],hy.1⟩
  calc
    _ ≤ probability μ (fun ys => A ys ∨ B ys) := prob_mono μ hmono
    _ ≤ _ := prob_or μ A B
    _ ≤ Real.exp (-k*r^2/8) + Real.exp (-k*r^2/8) :=
      add_le_add (destination_tail P a F s q k r hr hr') (destination_tail P a G s q k r hr hr')
    _ = _ := by ring

/-- Moving from the raw rows to any nearest feasible projection costs at most
a factor of two since the true model is a feasible competitor. -/
theorem nearest_projection {E : Type} {S : E → Type} (raw truth fit : RowValues S) (r : ℝ)
    (hraw : RowsWithin raw truth r) (hfit : RowsWithin raw fit r) : RowsWithin fit truth (2*r) := by
  intro e a F
  calc
    _ = |(raw e a F-truth e a F) - (raw e a F-fit e a F)| := by congr 1 <;> ring
    _ ≤ |raw e a F-truth e a F| + |raw e a F-fit e a F| := abs_sub _ _
    _ ≤ r+r := add_le_add (hraw e a F) (hfit e a F)
    _ = _ := by ring

private theorem prob_union_uniform {Ω I : Type} [Fintype I] (μ : Law Ω)
    (A : I → Ω → Prop) (b : ℝ) (hb : ∀ i, probability μ (A i) ≤ b) :
    probability μ (fun ω => ∃ i, A i ω) ≤ Fintype.card I * b := by
  refine (prob_union μ A).trans ?_
  calc
    _ ≤ ∑ _i : I, b := Finset.sum_le_sum (fun i _ => hb i)
    _ = _ := by simp [nsmul_eq_mul]

private theorem row_tail {S : Type} [Fintype S] [DecidableEq S] (P : S → Law S)
    (s a : S) {D n : ℕ} (hD : Fintype.card S ≤ D) (hn : 0 < n) (p₀ r : ℝ)
    (hp₀ : 0 < p₀) (hp : ∀ y, p₀ ≤ probability (P y) (· = a)) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    probability (paths P s (n+1)) (fun ys => ∃ F : Finset S,
        r < |empirical a (· ∈ F) s (n+1) ys - probability (P a) (· ∈ F)|) ≤
      Real.exp (-p₀*n/8) + 2^D * (2*Real.exp (-(p₀*n/2)*r^2/8)) := by
  let μ := paths P s (n+1)
  let N := departures a s (n+1)
  let k := p₀*n/2
  have hk : 0 < k := by dsimp [k]; positivity
  let dev := fun (F : Finset S) ys => k ≤ N ys ∧
    r < |empirical a (· ∈ F) s (n+1) ys - probability (P a) (· ∈ F)|
  let b := 2*Real.exp (-k*r^2/8)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd (F : Finset S) : probability μ (dev F) ≤ b :=
    deviation_tail P s a (· ∈ F) _ k r hk hr hr'
  have hcount : (Fintype.card (Finset S) : ℝ) ≤ (2 : ℝ)^D := by
    rw [Fintype.card_finset, Nat.cast_pow]
    norm_num only [Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hD
  refine (prob_mono μ (B := fun ys => N ys < k ∨ ∃ F, dev F ys) ?_).trans ?_
  · rintro ys ⟨F,hF⟩
    rcases lt_or_ge (N ys) k with h | h
    · exact Or.inl h
    · exact Or.inr ⟨F,h,hF⟩
  · exact (prob_or μ _ _).trans (add_le_add (departure_tail P a p₀ hp n s)
      ((prob_union_uniform μ dev b hd).trans (mul_le_mul_of_nonneg_right hcount hb)))

theorem projected_estimation_tail : ProjectedEstimationTail := by
  intro E Ω _ S _ _ D hD P p₀ hp₀ hp n hn μ initial obs hmarg
  dsimp only
  intro fit hfit r hr hr'
  let truth : RowValues S := fun e a F => probability (P e a) (· ∈ F)
  let raw : Ω → RowValues S := fun ω e a F => empirical a (· ∈ F) (obs e ω).1 (n+1) (obs e ω).2
  let bad := fun e (a : S e) ω => ∃ F, r < |raw ω e a F - truth e a F|
  let b := Real.exp (-p₀*n/8) + 2^D * (2*Real.exp (-(p₀*n/2)*r^2/8))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbad (e : E) (a : S e) : probability μ (bad e a) ≤ b := by
    let fail := fun (z : S e × Steps (S e) (n+1)) => ∃ F : Finset (S e),
      r < |empirical a (· ∈ F) z.1 (n+1) z.2 - probability (P e a) (· ∈ F)|
    change μ.mean (fun ω => indicator fail (obs e ω)) ≤ b
    rw [hmarg e (indicator fail)]
    calc
      _ ≤ (initial e).mean (fun _ => b) := (initial e).mono _ _
        (fun s => row_tail (P e) s a (hD e) hn p₀ r hp₀ (fun y => hp e y a) hr hr')
      _ = _ := (initial e).constant _
  have hEdge (e : E) : probability μ (fun ω => ∃ a, bad e a ω) ≤ D*b :=
    (prob_union_uniform μ (bad e) b (hbad e)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD e)) hb)
  refine (prob_mono μ (B := fun ω => ∃ e a, bad e a ω) ?_).trans ?_
  · intro ω hω
    by_contra hnone
    have hraw : RowsWithin (raw ω) truth r := by
      intro e a F
      exact le_of_not_gt (fun ht => hnone ⟨e,a,F,ht⟩)
    exact hω (nearest_projection _ _ _ _ hraw (hfit ω r hraw))
  · have hx := prob_union_uniform μ (fun e ω => ∃ a, bad e a ω) (D*b) hEdge
    convert hx using 1 <;> dsimp [b] <;> ring

#print axioms projected_estimation_tail

private theorem empirical_unit {S : Type} (a : S) (F : S → Prop) (s : S)
    (q : ℕ) (ys : Steps S q) : 0 ≤ empirical a F s q ys ∧ empirical a F s q ys ≤ 1 := by
  have hc (n : ℕ) (x : S) (z : Steps S n) :
      0 ≤ centered a F 0 x n z ∧ centered a F 0 x n z ≤ departures a x n z := by
    induction n generalizing x with
    | zero => simp [centered, departures]
    | succ n ih =>
      rcases z with ⟨y,z⟩
      obtain ⟨h₁,h₂⟩ := ih y z
      have hx := (indicator_unit (· = a) x).1
      have hy := indicator_unit F y
      simp only [centered, departures, sub_zero]
      exact ⟨add_nonneg (mul_nonneg hx hy.1) h₁,
        add_le_add (by simpa using mul_le_mul_of_nonneg_left hy.2 hx) h₂⟩
  by_cases hz : departures a s q ys = 0
  · simpa [empirical, hz] using indicator_unit F a
  · obtain ⟨hl,hu⟩ := hc q s ys
    have hn := lt_of_le_of_ne (hl.trans hu) (Ne.symm hz)
    rw [empirical, if_neg hz]
    exact ⟨div_nonneg hl hn.le, (div_le_one hn).mpr hu⟩

private theorem calibrate_tail (A p δ : ℝ) (D n : ℕ) (hA : 0 < A)
    (hp : 0 < p) (hδ : 0 < δ) (hn : 1 ≤ (n : ℝ))
    (X : ℝ) (hX : 0 ≤ X) (heX : Real.exp (-X) = δ / (4*A))
    (hq : 32*X ≤ p*(n+1)) :
    let r := 6 * Real.sqrt (((D : ℝ)+X)/(p*(n+1)))
    A * (Real.exp (-p*n/8) + 2^D * (2*Real.exp (-(p*n/2)*r^2/8))) ≤ δ := by
  dsimp only
  let r := 6 * Real.sqrt (((D : ℝ)+X)/(p*(n+1)))
  have hden : 0 < p*((n : ℝ)+1) := by positivity
  have hnum : 0 ≤ (D : ℝ) + X := by positivity
  have hr : r^2 * (p*((n : ℝ)+1)) = 36 * ((D : ℝ)+X) := by
    dsimp [r]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hnum hden.le)]
    field_simp <;> ring
  have hhalf : p*((n : ℝ)+1) ≤ 2*(p*n) := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hn)]
  have hlow₁ : -p*n/8 ≤ -X := by nlinarith
  have hlow₂ : -(p*n/2)*r^2/8 ≤ -(D : ℝ)-X := by
    have h := mul_le_mul_of_nonneg_right hhalf (sq_nonneg r)
    nlinarith
  have hp2 : (2 : ℝ)^D ≤ Real.exp D := by
    calc
      _ ≤ (Real.exp 1)^D := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  have hs : (2 : ℝ)^D * Real.exp (-(p*n/2)*r^2/8) ≤ Real.exp (-X) := by
    calc
      _ ≤ Real.exp D * Real.exp (-(D : ℝ)-X) := mul_le_mul hp2 (Real.exp_le_exp.mpr hlow₂)
        (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring
  calc
    _ ≤ A*(Real.exp (-X) + 2 * Real.exp (-X)) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      apply add_le_add (Real.exp_le_exp.mpr hlow₁)
      change 2^D * (2*Real.exp (-(p*n/2)*r^2/8)) ≤ _
      linarith only [mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := by rw [heX]; field_simp; nlinarith

theorem uniform_transition_estimation : UniformTransitionEstimation := by
  classical
  intro E Ω _ _ S _ _ _ D q hD P p₀ δ hp hpRow hδ hδ'
  let A := (Fintype.card E : ℝ)*D
  let X := Real.log (4*(Fintype.card E : ℝ)*D/δ)
  change 32*p₀⁻¹*X ≤ q → _
  intro hq μ initial obs hmarg
  dsimp only
  intro fit hfit
  let e₀ : E := Classical.choice inferInstance
  let a₀ : S e₀ := Classical.choice inferInstance
  have hp1 : p₀ ≤ 1 := (hpRow e₀ a₀ a₀).trans
    (mean_unit _ (indicator_unit (· = a₀))).2
  have hE : 1 ≤ (Fintype.card E : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card E from Fintype.card_pos)
  have hD1 : 1 ≤ (D : ℝ) := by
    exact_mod_cast (show 1 ≤ D from (Fintype.card_pos (α := S e₀)).trans_le (hD e₀))
  have hA1 : 1 ≤ A := by dsimp [A]; nlinarith [mul_le_mul_of_nonneg_right hE (zero_le_one.trans hD1)]
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have harg : 0 < 4*A/δ := by positivity
  have hXE : X = Real.log (4*A/δ) := by dsimp [X,A]; congr 2 <;> ring
  have hX : 1 ≤ X := by
    rw [hXE, Real.le_log_iff_exp_le harg]
    apply (le_div_iff₀ hδ).mpr
    have h := mul_le_mul_of_nonneg_left hδ'.le (Real.exp_pos 1).le
    nlinarith [Real.exp_one_lt_d9]
  have hq' : 32*X ≤ p₀*q := calc
    32*X = p₀ * (32*p₀⁻¹*X) := by field_simp
    _ ≤ p₀*q := mul_le_mul_of_nonneg_left hq hp.le
  have hnq : 2 ≤ q := by
    by_contra! hle
    have hc : (q : ℝ) ≤ 1 := by exact_mod_cast (show q ≤ 1 by omega)
    have h := mul_le_mul_of_nonneg_left hc hp.le
    nlinarith
  cases q with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    have hnr : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    let truth : RowValues S := fun e a F => probability (P e a) (· ∈ F)
    let raw : Ω → RowValues S := fun ω e a F =>
      empirical a (· ∈ F) (obs e ω).1 (n+1) (obs e ω).2
    let r := 6 * Real.sqrt (((D : ℝ)+X)/(p₀*(n+1)))
    have hr : 0 ≤ r := by dsimp [r]; positivity
    let good := fun ω => RowsWithin (fit ω) truth (2*r)
    have hcomp := prob_compl μ good
    have hf : probability μ (fun ω => ¬ good ω) ≤ δ := by
      by_cases hr' : r ≤ 1
      · have htail := projected_estimation_tail E Ω S D hD P p₀ hp hpRow n hn μ initial obs hmarg
          fit hfit r hr hr'
        have heX : Real.exp (-X) = δ/(4*A) := by
          rw [Real.exp_neg, hXE, Real.exp_log harg]
          field_simp
        apply htail.trans
        apply calibrate_tail A p₀ δ D n hA hp hδ hnr X (zero_le_one.trans hX) heX
        simpa only [Nat.cast_succ] using hq'
      · have hs (ω : Ω) : RowsWithin (raw ω) truth 1 := by
          intro e a F
          obtain ⟨hl,hu⟩ := empirical_unit a (· ∈ F) (obs e ω).1 (n+1) (obs e ω).2
          have ht := mean_unit (P e a) (indicator_unit (· ∈ F))
          change |_ - (P e a).mean (indicator (· ∈ F))| ≤ 1
          exact abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
        have hall (ω : Ω) : good ω := by
          intro e a F
          have hj := nearest_projection _ _ _ _ (hs ω) (hfit ω 1 (hs ω)) e a F
          exact hj.trans (by linarith)
        have hz : (fun ω => indicator (fun w => ¬ good w) ω) = fun _ => (0 : ℝ) := by
          funext ω
          simp [indicator,hall ω]
        change μ.mean (fun ω => indicator (fun w => ¬ good w) ω) ≤ δ
        rw [hz, μ.constant]
        exact hδ.le
    have hout : 1 - δ ≤ probability μ good := by linarith
    have hrad : 12 * Real.sqrt (((D : ℝ)+X)/(p₀*((n+1 : ℕ) : ℝ))) = 2*r := by
      simp only [Nat.cast_add, Nat.cast_one]
      dsimp [r]
      ring
    change 1-δ ≤ probability μ (fun ω => RowsWithin (fit ω) truth
      (12 * Real.sqrt (((D : ℝ)+X)/(p₀*((n+1 : ℕ) : ℝ)))))
    rw [hrad]
    exact hout

#print axioms uniform_transition_estimation

end RestlessMatchings.Estimation
