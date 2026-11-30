import Statements.Certificate
import Proofs.Planning

namespace RestlessMatchings.Planning

open RestlessMatchings.Prediction RestlessMatchings.BiasPerturbation
open scoped BigOperators

/-- A dual upper certificate only requires a lower bound on the terminal
potential. This allows an age-price term that grows with actual elapsed age. -/
theorem upper_gain_of_dual {Z A : Type} (q : Model Z A) (g lo : ℝ) (h : Z → ℝ)
    (hlo : ∀ z, lo ≤ h z) (dual : ∀ z a, score q h z a ≤ g + h z) : UpperGain q g := by
  intro π z ε hε
  have blocks (n : ℕ) : ∀ y, blockReward q π n y ≤ n * g + h y - lo := by
    induction n with
    | zero => intro y; simpa [blockReward] using sub_nonneg.mpr (hlo y)
    | succ n ih =>
      intro y
      let μ := q.next y (π y)
      have hi (x : Z) : blockReward q π n x ≤ ((n : ℝ) * g - lo) + h x := by linarith [ih x]
      have he := μ.mono (blockReward q π n) (fun x => ((n : ℝ) * g - lo) + h x) hi
      rw [μ.add (fun _ => (n : ℝ) * g - lo) h, μ.constant] at he
      have hstep := dual y (π y)
      change q.reward y (π y) + μ.mean h ≤ g + h y at hstep
      change q.reward y (π y) + μ.mean (blockReward q π n) ≤ (n + 1 : ℕ) * g + h y - lo
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((h z - lo) / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hlarge := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hn))
  linarith [blocks n z]

/-- Extract a gain comparison from a finite-block floor, even when the
planner has no known bias or ACOE. -/
theorem gain_of_block_floor {Z A : Type} (q : Model Z A) (π : Z → A) (z : Z) (g B gplan : ℝ)
    (floor : ∀ n : ℕ, n * g - B ≤ blockReward q π n z)
    (upper : UpperGain q gplan) : g ≤ gplan := by
  by_contra! h
  let ε := (g - gplan) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N, hN⟩ := upper π z ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (B / ε)
  let n := max m N
  have hn : B / ε < (n : ℝ) := hm.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  have hlarge := (div_lt_iff₀ hε).mp hn
  have hreward := (floor n).trans (hN n (le_max_right _ _))
  dsimp [ε] at hlarge hreward
  linarith

/-- Age-one positivity at a minimum-potential state bounds the whole local span. -/
theorem reset_span {S : Type} [Fintype S] (row v : S → ℝ) (p₀ : ℝ)
    (hp : 0 < p₀) (hr : ∀ x, p₀ ≤ row x) (hv : ∀ x, 0 ≤ v x)
    (hdual : (∑ x, row x * v x) ≤ 1) (x y : S) : |v x - v y| ≤ 1 / p₀ := by
  have bound (k : S) : v k ≤ 1 / p₀ := by
    apply (le_div_iff₀ hp).2
    rw [mul_comm]
    apply (mul_le_mul_of_nonneg_right (hr k) (hv k)).trans
    exact (Finset.single_le_sum (fun j _ => mul_nonneg (hp.le.trans (hr j)) (hv j))
      (Finset.mem_univ k)).trans hdual
  exact abs_le.mpr ⟨by linarith [bound y, hv x], by linarith [bound x, hv y]⟩

/-- The zero-potential feasible competitor and the age-one dual constraint
at a minimizing state give the reset-potential estimate used in the certificate. -/
theorem reset_span_from_feasible_dual {S : Type} [Fintype S] (row v : S → ℝ)
    (p₀ c w rmin : ℝ) (hp : 0 < p₀) (hr : ∀ x, p₀ ≤ row x) (hv : ∀ x, 0 ≤ v x)
    (hw : 0 < w) (hcompetitor : w ≤ max 0 (1 - c)) (hmin : 0 ≤ rmin)
    (hfeasible : rmin + (∑ x, row x * v x) ≤ c + w) (x y : S) :
    |v x - v y| ≤ 1 / p₀ := by
  have hlast : (∑ x, row x * v x) ≤ 1 := by
    rcases le_total 0 (1 - c) with hc | hc
    · rw [max_eq_right hc] at hcompetitor
      linarith
    · rw [max_eq_left hc] at hcompetitor
      linarith
  exact reset_span row v p₀ hp hr hv hlast x y

theorem certificate_transfer : CertificateStatement := by
  intro E A _ S T _ _ design P Q H Λ p₀ u α κ gplan hΛ hp₀ hu hα htv hr hH
  dsimp only
  intro sp B hb hosc hupper z a offset v minRow hv hmin hdual hcert
  let c := (H : ℝ) * (1 + Λ) * u
  have hscore (y : (e : E) → T e) (act : A) :
      score (observationModel design P) sp.bias y act ≤
        score (observationModel design Q) sp.bias y act + c := by
    let ys := design.selected act
    let f := fun obs => sp.bias (nextLabel (design.ageBase y) design.record ys obs)
    have hsum := matching_score_difference (P y) (Q y) u hu (htv y)
      (design.ageBase y) design.record sp.bias Λ hΛ hosc design.reward hr ys H (hH act)
    have hr' := le_abs_self (Prediction.reward (P y) design.reward ys -
      Prediction.reward (Q y) design.reward ys)
    have hf' := le_abs_self ((productLaw (P y) ys).mean f - (productLaw (Q y) ys).mean f)
    change Prediction.reward (P y) design.reward ys + (productLaw (P y) ys).mean f ≤
      Prediction.reward (Q y) design.reward ys + (productLaw (Q y) ys).mean f + c
    change |Prediction.reward (P y) design.reward ys - Prediction.reward (Q y) design.reward ys| +
      |(productLaw (P y) ys).mean f - (productLaw (Q y) ys).mean f| ≤ c at hsum
    linarith
  have hfloor (n : ℕ) : n * (sp.gain - c) - B ≤
      blockReward (observationModel design Q) sp.select n z := by
    have h := block_lower (observationModel design Q) sp.select sp.bias (sp.gain - c)
      (sp.bias z + B) (fun y => by linarith [hb y z])
      (fun y => by linarith [sp.attain y, hscore y (sp.select y)]) n z
    linarith
  have hg := gain_of_block_floor _ sp.select z _ B gplan hfloor hupper
  have hdiv := div_le_div_of_nonneg_right hg (show 0 ≤ α by linarith)
  have localError (e : E) :
      (Q z e).mean (v e) ≤ (P z e).mean (v e) + (1 / p₀) * u := by
    have h := tv_test_span (P z e) (Q z e) (htv z e) (by positivity : 0 ≤ 1 / p₀)
      (v e) (reset_span (minRow e) (v e) p₀ hp₀ (hmin e) (hv e) (hdual e))
    linarith [neg_le_abs ((P z e).mean (v e) - (Q z e).mean (v e))]
  have accum (es : List E) : Prediction.reward (Q z) v es ≤
      Prediction.reward (P z) v es + (es.length : ℝ) * ((1 / p₀) * u) := by
    induction es with
    | nil => simp [Prediction.reward]
    | cons e es ih =>
      simp only [Prediction.reward, List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_succ, add_mul, one_mul] at *
      linarith [localError e]
  have hbudget := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hH a) : ((design.selected a).length : ℝ) ≤ H)
    (show 0 ≤ (1 / p₀) * u by positivity)
  have hsum := accum (design.selected a)
  dsimp only [c] at hdiv
  dsimp only [chargedCredit] at hcert ⊢
  simp only [div_eq_mul_inv] at hdiv hcert hbudget hsum ⊢
  linarith only [hdiv, hcert, hbudget, hsum]

#print axioms upper_gain_of_dual
#print axioms reset_span_from_feasible_dual
#print axioms certificate_transfer

end RestlessMatchings.Planning
