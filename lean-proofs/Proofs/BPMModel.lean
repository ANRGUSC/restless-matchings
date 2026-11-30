import Statements.BPMModel
import Proofs.BPMFactor

namespace RestlessMatchings.Planning.BPM

open RestlessMatchings.Prediction RestlessMatchings.BiasPerturbation
open scoped BigOperators

variable {U V E A : Type} [DecidableEq E] {S : E → Type}

theorem mean_sum {Z : Type} (μ : Law Z) (M : Finset E) (f : E → Z → ℝ) :
    μ.mean (fun z => ∑ e ∈ M, f e z) = ∑ e ∈ M, μ.mean (f e) := by
  classical
  induction M using Finset.induction_on with
  | empty => simp [Law.constant]
  | @insert e M he ih =>
    simp only [Finset.sum_insert he]
    rw [μ.add (f e) (fun z => ∑ i ∈ M, f i z), ih]

theorem mean_component {T : E → Type} (p : (i : E) → Law (S i)) (base : (i : E) → T i)
    (record : (i : E) → S i → T i) (e : E) (f : T e → ℝ) (es : List E) :
    (productLaw p es).mean (fun obs => f (nextLabel base record es obs e)) =
      if e ∈ es then (p e).mean (fun x => f (record e x)) else f (base e) := by
  induction es with
  | nil => simp [productLaw, Law.point, nextLabel]
  | cons i es ih =>
    by_cases hi : e = i
    · subst i
      simp [productLaw, Law.bind, Law.map, Law.point, nextLabel, Law.constant]
    · simp [productLaw, Law.bind, Law.map, Law.point, nextLabel, hi, Function.update_of_ne hi,
        ih, Law.constant]

theorem additive_score [Fintype E] (ch : Channels E S) (acts : A → Finset E)
    (φ : (e : E) → S e × ℕ → ℝ) (z : Labels S) (a : A) :
    score (ch.model acts) (globalPotential φ) z a =
      ∑ e, if e ∈ acts a then (ch.predictive z e).mean (ch.reward e) +
        (ch.predictive z e).mean (fun x => φ e (x,0)) else φ e (aged z e) := by
  classical
  let p := ch.predictive z
  let M := acts a
  have h (e : E) := mean_component p (aged z) (fun _ x => (x,0)) e (φ e) M.toList
  change (∑ e ∈ M, (p e).mean (ch.reward e)) + (productLaw p M.toList).mean
    (fun obs => ∑ e, φ e (after z M obs e)) = _
  rw [mean_sum]
  have hr : (∑ e ∈ M, (p e).mean (ch.reward e)) =
      ∑ e : E, if e ∈ M then (p e).mean (ch.reward e) else 0 := by simp
  rw [hr, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  change (if e ∈ M then (p e).mean (ch.reward e) else 0) +
    (productLaw p M.toList).mean (fun obs => φ e (nextLabel (aged z) (fun _ x => (x,0))
      M.toList obs e)) = if e ∈ M then _ else _
  rw [h]
  by_cases he : e ∈ M <;> simp [he, M, p] at *

private theorem mean_upper_reset (μ : Law (S e)) (r v : S e → ℝ) (w : ℝ) :
    μ.mean r + μ.mean (fun x => v x + w - r x) = μ.mean v + w := by
  rw [← μ.add r (fun x => v x + w - r x)]
  have h : (fun x => r x + (v x + w - r x)) = (fun x => v x + w) := by funext x; ring
  rw [h, μ.add v (fun _ => w), μ.constant]

theorem matching_dual : MatchingDualStatement := by
  intro U V E A _ _ _ _ _ _ S ch acts left right w pL pR v hw hpL hpR hv hm hd
  dsimp only
  constructor
  · intro z
    rw [show -(Fintype.card E : ℝ) = ∑ _ : E, (-1 : ℝ) by simp]
    apply Finset.sum_le_sum
    intro e _
    dsimp only [upperLocal]
    have hh : 0 ≤ w e * ((z e).2 + 1 : ℕ) := by positivity [hw e]
    linarith [(hv e (z e).1), (ch.bounded e (z e).1).2]
  · intro z a
    let M := acts a
    let c := fun e => pL (left e) + pR (right e)
    let φ := upperLocal ch w v
    have vertexBound {X : Type} [Fintype X] [DecidableEq X] (g : E → X) (px : X → ℝ)
        (hg : DistinctEndpoints g M) (hpx : ∀ x, 0 ≤ px x) :
        (∑ e ∈ M, px (g e)) ≤ ∑ x, px x := by
      rw [← Finset.sum_image hg]
      exact Finset.sum_le_univ_sum_of_nonneg hpx
    have hprice : (∑ e, if e ∈ M then c e else 0) ≤ (∑ u, pL u) + ∑ x, pR x := by
      simpa [c, Finset.sum_add_distrib] using
        add_le_add (vertexBound left pL (hm a).1 hpL) (vertexBound right pR (hm a).2 hpR)
    have step (e : E) : (if e ∈ M then (ch.predictive z e).mean (ch.reward e) +
        (ch.predictive z e).mean (fun x => φ e (x,0)) else φ e (aged z e)) ≤
        (if e ∈ M then c e else 0) + w e + φ e (z e) := by
      by_cases he : e ∈ M
      · simp only [if_pos he]
        have hlocal := hd e (z e).1 (age z e) (Nat.succ_pos _)
        have hreset := mean_upper_reset (ch.predictive z e) (ch.reward e) (v e) (w e)
        have hφ (x : S e) : φ e (x,0) = v e x + w e - ch.reward e x := by simp [φ, upperLocal]
        simp only [hφ]
        rw [hreset]
        change _ ≤ pL (left e) + pR (right e) + w e +
          (v e (z e).1 + w e * (age z e : ℝ) - ch.reward e (z e).1)
        change ch.reward e (z e).1 + (ch.predictive z e).mean (v e) - v e (z e).1 ≤ _ at hlocal
        linarith
      · simp only [if_neg he, zero_add, φ, upperLocal, aged]
        push_cast
        linarith
    have h := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset E)) => step e)
    simp only [Finset.sum_add_distrib] at h
    rw [additive_score]
    change _ ≤ (∑ u, pL u) + (∑ x, pR x) + (∑ e, w e) + ∑ e, φ e (z e)
    exact le_trans h (add_le_add (add_le_add hprice le_rfl) le_rfl)

#print axioms additive_score
#print axioms matching_dual

end RestlessMatchings.Planning.BPM
