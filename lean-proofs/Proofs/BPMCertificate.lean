import Statements.DesignatedCertificate
import Proofs.Certificate

namespace RestlessMatchings.Planning

open RestlessMatchings.Prediction RestlessMatchings.BiasPerturbation
open scoped BigOperators

theorem stationary_reward {Z A : Type} (q : Model Z A) (π : Z → A) (n : ℕ) :
    ∀ hist z, historyReward q (fun _ y => Law.point (π y)) n hist z = blockReward q π n z := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro hist z
    change q.reward z (π z) + (q.next z (π z)).mean
      (historyReward q (fun _ y => Law.point (π y)) n ((z, π z)::hist)) =
      q.reward z (π z) + (q.next z (π z)).mean (blockReward q π n)
    rw [funext (ih ((z,π z)::hist))]

theorem history_ceiling {Z A : Type} (q : Model Z A) (π : HistoryPolicy Z A)
    (H : ℝ) (hr : ∀ z a, q.reward z a ≤ H) (n : ℕ) :
    ∀ hist z, historyReward q π n hist z ≤ n * H := by
  induction n with
  | zero => intros; simp [historyReward]
  | succ n ih =>
    intro hist z
    have each (a : A) : q.reward z a + (q.next z a).mean
        (historyReward q π n ((z,a)::hist)) ≤ (n + 1 : ℕ) * H := by
      have h := (q.next z a).mono _ (fun _ => (n : ℝ) * H) (ih ((z,a)::hist))
      rw [Law.constant] at h
      push_cast
      linarith [hr z a]
    have h := (π hist z).mono _ (fun _ => (n + 1 : ℕ) * H) each
    simpa only [Law.constant, historyReward] using h

/-- A selector simulated through its actual observation kernel is an
admissible same-information policy. A uniform finite-horizon floor hence
lower-bounds the optimal long-run average, even for a planning model with
no bias equation. -/
theorem floor_le_optimal_average {Z A : Type} (q : Model Z A)
    (π : Z → A) (z : Z) (g B H : ℝ) (hr : ∀ y a, q.reward y a ≤ H)
    (floor : ∀ n : ℕ, n * g - B ≤ blockReward q π n z) : g ≤ optimalAverage q z := by
  apply le_csSup
  · refine ⟨H, ?_⟩
    rintro g' ⟨policy, hpolicy⟩
    by_contra! h
    let ε := (g' - H) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N, hN⟩ := hpolicy ε hε
    have hgt : H < g' - ε := by dsimp [ε]; linarith
    have hpos : 0 < ((N+1 : ℕ) : ℝ) := by positivity
    exact (not_lt_of_ge ((hN (N+1) (Nat.le_succ _)).trans
      (history_ceiling q policy H hr _ [] z))) (mul_lt_mul_of_pos_left hgt hpos)
  · refine ⟨fun _ y => Law.point (π y), ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (B / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [stationary_reward]
    have h := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hn))
    linarith [floor n]

/-- The normalized state potential used by BPM has span at most 1/p₀.
The age-one expectation below is derived from its switching weights,
the minimizing row, and dual feasibility. -/
theorem minimum_potential_span {S D : Type} [Fintype S] [DecidableEq S]
    (K : ThresholdData S D) (c w p₀ : ℝ) (v : S → ℝ) (hp : 0 < p₀)
    (hr : UnitTest K.reward) (hw : 0 < w) (opt : K.Minimizes c w)
    (feas : K.Feasible c w v) (hv : ∀ i, 0 ≤ v i) (minzero : ∃ i, v i = 0)
    (rowpos : ∀ i j, p₀ ≤ plannerEntry K i 1 j) (x y : S) :
    |v x - v y| ≤ 1 / p₀ := by
  classical
  obtain ⟨m, hm⟩ := minzero
  have hcomp : w ≤ max 0 (1 - c) := by
    apply opt.2
    refine ⟨le_max_left _ _, fun _ => 0, ?_⟩
    intro i n hn
    have ageCast : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have htime := mul_le_mul_of_nonneg_right ageCast (le_max_left 0 (1-c))
    have hc := le_max_right 0 (1-c)
    simp only [ThresholdData.slack, ThresholdData.drift, sub_self, mul_zero,
      Finset.sum_const_zero, sub_zero]
    linarith [(hr i).2]
  have weighted : (∑ j, plannerEntry K m 1 j * v j) = K.factor m 1 * K.drift v m := by
    rw [ThresholdData.drift, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : m = j
    · subst j; simp [plannerEntry, hm]
    · simp only [plannerEntry, if_neg he, hm, sub_zero]
      ring
  have hfeas := feas m 1 (by decide)
  have hrow : K.reward m + (∑ j, plannerEntry K m 1 j * v j) ≤ c + w := by
    rw [weighted]
    dsimp only [ThresholdData.slack] at hfeas
    norm_num at hfeas
    linarith
  exact reset_span_from_feasible_dual (plannerEntry K m 1) v p₀ c w (K.reward m) hp
    (rowpos m) hv hw hcomp (hr m).1 hrow x y

theorem designated_certificate : DesignatedCertificate := by
  intro E A Full _ S T D _ _ _ _ design designate P Q H Λ p₀ u α κ hΛ hp₀ hu hα htv hr hH
  dsimp only
  intro sp B hb hosc z a offset K c w v last hreward _ hrow hselected hcert
  let cost := (H : ℝ) * (1 + Λ) * u
  let q := observationModel design Q
  let selector := fun y => designate (sp.select y)
  have hstep (y : (e : E) → T e) : sp.gain - cost + sp.bias y ≤
      score q sp.bias y (selector y) := by
    let M := design.selected (selector y)
    let f := fun obs => sp.bias (nextLabel (design.ageBase y) design.record M obs)
    have hsum := matching_score_difference (P y) (Q y) u hu (htv y)
      (design.ageBase y) design.record sp.bias Λ hΛ hosc design.reward hr M H (hH _)
    have heq := sp.attain y
    change sp.gain + sp.bias y = Prediction.reward (P y) design.reward M +
      (productLaw (P y) M).mean f at heq
    change sp.gain - cost + sp.bias y ≤ Prediction.reward (Q y) design.reward M +
      (productLaw (Q y) M).mean f
    change |Prediction.reward (P y) design.reward M - Prediction.reward (Q y) design.reward M| +
      |(productLaw (P y) M).mean f - (productLaw (Q y) M).mean f| ≤ cost at hsum
    linarith [le_abs_self (Prediction.reward (P y) design.reward M -
      Prediction.reward (Q y) design.reward M), le_abs_self
      ((productLaw (P y) M).mean f - (productLaw (Q y) M).mean f)]
  have ceiling (y : (e : E) → T e) (act : A) : q.reward y act ≤ H := by
    have bound (M : List E) : Prediction.reward (Q y) design.reward M ≤ M.length := by
      induction M with
      | nil => simp [Prediction.reward]
      | cons e M ih =>
        have he := (Q y e).mono _ (fun _ => 1) (fun j => (hr e j).2)
        rw [Law.constant] at he
        simp only [Prediction.reward, List.map_cons, List.sum_cons, List.length_cons,
          Nat.cast_succ] at *
        linarith
    exact (bound _).trans (Nat.cast_le.mpr (hH act))
  have hg : sp.gain - cost ≤ optimalAverage q z := by
    apply floor_le_optimal_average q selector z _ B H ceiling
    intro n
    have h := block_lower q selector sp.bias (sp.gain - cost) (sp.bias z + B)
      (fun y => by linarith [hb y z]) hstep n z
    linarith
  have hdiv := div_le_div_of_nonneg_right hg (show 0 ≤ α by linarith)
  have accum (es : List E) (hsub : ∀ e ∈ es, e ∈ design.selected a) :
      Prediction.reward (Q z) v es ≤ Prediction.reward (P z) v es +
        (es.length : ℝ) * ((1 / p₀) * u) := by
    induction es with
    | nil => simp [Prediction.reward]
    | cons e es ih =>
      obtain ⟨hw, opt, feas, hv, h0⟩ := hselected e (hsub e (by simp))
      have hr' : UnitTest (K e).reward := fun i => by simpa only [hreward] using hr e i
      have h := tv_test_span (P z e) (Q z e) (htv z e) (by positivity : 0 ≤ 1 / p₀)
        (v e) (minimum_potential_span (K e) _ _ _ _ hp₀ hr' hw opt feas hv h0 (hrow e))
      have htail := ih (fun j hj => hsub j (List.mem_cons_of_mem _ hj))
      simp only [Prediction.reward, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ,
        add_mul, one_mul] at *
      linarith [neg_le_abs ((P z e).mean (v e) - (Q z e).mean (v e))]
  have hsum := accum (design.selected a) (fun _ h => h)
  have hbudget := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hH a) : ((design.selected a).length : ℝ) ≤ H)
    (show 0 ≤ (1 / p₀) * u by positivity)
  change optimalAverage q z / α - κ ≤ offset + Prediction.reward (Q z) v (design.selected a)
    at hcert
  dsimp only [cost] at hdiv
  dsimp only [chargedCredit]
  simp only [div_eq_mul_inv] at hdiv hcert hbudget hsum ⊢
  linarith only [hdiv, hcert, hbudget, hsum]

theorem bpm_certificate : BPMCertificateStatement := by
  intro E A _ S T D _ _ _ _ design P Q H Λ p₀ u α κ
  exact designated_certificate design (id : A → A) P Q H Λ p₀ u α κ

#print axioms designated_certificate
#print axioms floor_le_optimal_average
#print axioms minimum_potential_span
#print axioms bpm_certificate

end RestlessMatchings.Planning
