import Statements.BPMFactor
import Proofs.BPMCertificate

namespace RestlessMatchings.Planning

open RestlessMatchings.Prediction
open scoped BigOperators

theorem residual_budgets : ResidualBudgetsStatement := by
  intro U V E _ _ _ _ _ _ left right w credit pL pR eligible M hw hm hs hr hi
  dsimp only
  classical
  let dl := fun u => |pL u - vertexPrice left w u|
  let dr := fun v => |pR v - vertexPrice right w v|
  have priceBound {X : Type} [Fintype X] (p actual : X → ℝ) :
      (∑ x, p x) ≤ (∑ x, actual x) + ∑ x, |p x - actual x| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => by linarith [le_abs_self (p x - actual x)]
  have budget := endpoint_accounting left right w
  change (∑ u, vertexPrice left w u) + (∑ v, vertexPrice right w v) = 2 * ∑ e, w e at budget
  constructor
  · unfold residualNorm
    linarith [priceBound pL (vertexPrice left w), priceBound pR (vertexPrice right w)]
  · let repair := fun e => if e ∈ M then dl (left e) + dr (right e) else 0
    have repaired := slot_drift left right w (fun e => credit e + repair e) eligible M hw hm
      (fun e he => by
        simp only [repair, if_pos he, dl, dr]
        linarith [hs e he, neg_le_abs (pL (left e) - vertexPrice left w (left e)),
          neg_le_abs (pR (right e) - vertexPrice right w (right e))])
      (fun e he hn => by simpa [repair, hn] using hr e he hn)
      (fun e hn => by
        have hnot : e ∉ M := fun h => hn (hm.1 h)
        simpa [repair, hnot] using hi e hn)
    have lhs : (∑ e ∈ M, dl (left e)) ≤ ∑ u, dl u := by
      rw [← Finset.sum_image hm.2.1.1]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
    have rhs : (∑ e ∈ M, dr (right e)) ≤ ∑ v, dr v := by
      rw [← Finset.sum_image hm.2.1.2]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
    rw [Finset.sum_add_distrib] at repaired
    have hrepair : (∑ e, repair e) ≤ residualNorm left right w pL pR := by
      dsimp only [repair, residualNorm, dl, dr] at *
      simpa only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib] using
        add_le_add lhs rhs
    linarith

private theorem dual_history_bound {Z A : Type} (q : Model Z A) (π : HistoryPolicy Z A)
    (g lo : ℝ) (ψ : Z → ℝ) (hlo : ∀ z, lo ≤ ψ z)
    (hdual : ∀ z a, score q ψ z a ≤ g + ψ z) (n : ℕ) :
    ∀ hist z, historyReward q π n hist z ≤ n * g + ψ z - lo := by
  induction n with
  | zero => intro hist z; simpa [historyReward] using sub_nonneg.mpr (hlo z)
  | succ n ih =>
    intro hist z
    have each (a : A) : q.reward z a + (q.next z a).mean
        (historyReward q π n ((z,a)::hist)) ≤ (n + 1 : ℕ) * g + ψ z - lo := by
      let μ := q.next z a
      have step (y : Z) : historyReward q π n ((z,a)::hist) y ≤ ((n : ℝ) * g - lo) + ψ y :=
        by linarith [ih ((z,a)::hist) y]
      have h := μ.mono _ (fun y => ((n : ℝ) * g - lo) + ψ y) step
      rw [μ.add (fun _ => (n : ℝ) * g - lo) ψ, μ.constant] at h
      have hbellman := hdual z a
      change q.reward z a + μ.mean ψ ≤ g + ψ z at hbellman
      change q.reward z a + μ.mean _ ≤ _
      push_cast
      linarith
    simpa only [historyReward, Law.constant] using
      (π hist z).mono _ (fun _ => (n + 1 : ℕ) * g + ψ z - lo) each

theorem optimal_average_upper {Z A : Type} (q : Model Z A) (gdual cap lo : ℝ)
    (ψ : Z → ℝ) (hlo : ∀ z, lo ≤ ψ z) (hdual : ∀ z a, score q ψ z a ≤ gdual + ψ z)
    (hcap : gdual ≤ cap) (hn : 0 ≤ cap) (z : Z) : optimalAverage q z ≤ cap := by
  by_cases hex : (attainableRates q z).Nonempty
  · apply csSup_le hex
    rintro g ⟨policy, hpolicy⟩
    apply le_trans _ hcap
    by_contra! h
    let d := (g - gdual) / 2
    have hd : 0 < d := by dsimp [d]; linarith
    obtain ⟨N,hN⟩ := hpolicy d hd
    obtain ⟨k,hk⟩ := exists_nat_gt ((ψ z - lo) / d)
    let n := max k N
    have hlarge := (div_lt_iff₀ hd).mp (hk.trans_le (Nat.cast_le.mpr (le_max_left k N)))
    have hblock := (hN n (le_max_right k N)).trans
      (dual_history_bound q policy gdual lo ψ hlo hdual n [] z)
    change ψ z - lo < (n : ℝ) * d at hlarge
    dsimp only [d] at hblock hlarge
    linarith
  · have hempty := Set.not_nonempty_iff_eq_empty.mp hex
    simpa only [optimalAverage,hempty,Real.sSup_empty] using hn

theorem certified_bpm_factor : CertifiedBPMFactor := by
  intro U V E Z A Y D _ _ _ _ _ _ left right w pL pR q bpm π eligible M credit ψ φ
    lo hi cap ε η hw hm hs hr hi' hlo hdual hb hslot hcap hε hη hnorm z y
  let B := ∑ e, w e
  let ξ := residualNorm left right w pL pR
  let gdual := (∑ u, pL u) + (∑ v, pR v) + B
  have hB : 0 ≤ B := Finset.sum_nonneg fun e _ => hw e
  have hξ : 0 ≤ ξ := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have budgets (t : Y) := residual_budgets left right w (credit t) pL pR (eligible t) (M t)
    hw (hm t) (hs t) (hr t) (hi' t)
  have hgb : gdual ≤ 3 * B + ξ := (budgets y).1
  have upper : optimalAverage q z ≤ 3 * B + ξ :=
    optimal_average_upper q gdual _ lo ψ hlo hdual hgb (by linarith) z
  have lower : B - ξ ≤ selectorAverage bpm π y := by
    apply le_csSup
    · refine ⟨cap, ?_⟩
      intro g hg
      by_contra! h
      let d := (g - cap) / 2
      have hd : 0 < d := by dsimp [d]; linarith
      obtain ⟨N,hN⟩ := hg d hd
      have hbound := history_ceiling bpm (fun _ z => Law.point (π z)) cap hcap (N+1) [] y
      rw [stationary_reward] at hbound
      have hgt : cap < g - d := by dsimp [d]; linarith
      exact (not_lt_of_ge ((hN (N+1) (Nat.le_succ _)).trans hbound))
        (mul_lt_mul_of_pos_left hgt (by positivity))
    · intro d hd
      obtain ⟨N,hN⟩ := exists_nat_gt ((hi - φ y) / d)
      refine ⟨N, fun n hn => ?_⟩
      have hlarge := (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn))
      have hfloor := block_lower bpm π φ (B-ξ) hi hb
        (fun t => by linarith [(budgets t).2, hslot t]) n y
      linarith
  exact approximation_from_residual B ξ η ε _ _ hB hε hη hnorm upper lower

#print axioms residual_budgets
#print axioms certified_bpm_factor

end RestlessMatchings.Planning
