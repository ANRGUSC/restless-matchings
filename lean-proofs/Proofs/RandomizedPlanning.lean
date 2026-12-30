import Statements.RandomizedPlanning
import Proofs.Planning

namespace RestlessMatchings.Planning
open RestlessMatchings.Prediction RestlessMatchings.BiasPerturbation

variable {Z A : Type}

/-- Point masses reproduce the original selector recursion at every horizon. -/
theorem randomizedBlockReward_point (m : Model Z A) (π : Z → A) (L : ℕ) :
    randomizedBlockReward m (fun z => Law.point (π z)) L = blockReward m π L := by
  induction L with
  | zero => funext z; rfl
  | succ n ih =>
    funext z
    rw [randomizedBlockReward, ih, blockReward]
    rfl

/-- A fixed randomized policy induces a one-action model. Taking the action
expectation after each observation preserves the conditioning on the label. -/
private noncomputable def policyModel (m : Model Z A) (π : Z → Law A) : Model Z Unit where
  reward z _ := (π z).mean (m.reward z)
  next z _ := (π z).bind (m.next z)

private theorem policy_score (m : Model Z A) (π : Z → Law A) (u : Z → ℝ) (z : Z) :
    score (policyModel m π) u z () = (π z).mean (score m u z) := by
  exact ((π z).add (m.reward z) (fun a => (m.next z a).mean u)).symm

private theorem policy_block (m : Model Z A) (π : Z → Law A) (L : ℕ) :
    blockReward (policyModel m π) (fun _ => ()) L = randomizedBlockReward m π L := by
  induction L with
  | zero => funext z; rfl
  | succ n ih =>
    funext z
    rw [blockReward, ih, policy_score, randomizedBlockReward]

/-- Averaging the score error costs no factor for the number of matchings. -/
private theorem average_upper (p q : Model Z A) (π : Z → Law A) (u : Z → ℝ)
    (c : ℝ) (hc : Within p q u c) (z : Z) :
    (π z).mean (score q u z) ≤ (π z).mean (score p u z) + c := by
  have step (a : A) : score q u z a ≤ score p u z a + c := by
    have hr := neg_le_abs (p.reward z a - q.reward z a)
    have hk := neg_le_abs ((p.next z a).mean u - (q.next z a).mean u)
    unfold score
    linarith [hc z a]
  have h := (π z).mono _ _ step
  rw [(π z).add (score p u z) (fun _ => c), (π z).constant] at h
  exact h

/-- From edgewise total variation to the finite-block guarantee for any
stationary randomized planner, including zero-probability actions. -/
theorem randomized_planning : RandomizedPlanningStatement := by
  intro E A _ S T _ _ design P Q H ρ δ hρ hρ' hδ hrow herr hr hlen
  dsimp only
  intro sp sq π gπ u B ε b hsp hoscP hsq hu hb hosc hgain heq
  let Λ := (1 - ρ)⁻¹
  have hΛ : 0 ≤ Λ := inv_nonneg.mpr (sub_nonneg.mpr hρ'.le)
  have error_bound (v : ((e : E) → T e) → ℝ) (c : ℝ) (hc : 0 ≤ c)
      (hv : LabelOscillation v c) :
      Within (informationModel design P) (informationModel design Q) v (H * Λ * (1 + c) * δ) := by
    intro z a
    let p := fun e => predict (P e) (design.start z e) (design.age z e)
    let q := fun e => predict (Q e) (design.start z e) (design.age z e)
    have he (e : E) : TVLe (p e) (q e) (Λ * δ) :=
      prediction_power _ _ _ hρ hρ' hδ (contracts_of_row_diameter _ _ hρ (hrow e)) (herr e) _
    have hs := matching_score_difference p q (Λ * δ) (mul_nonneg hΛ hδ) he
      (design.ageBase z) design.record v c hc hv design.reward hr (design.selected a) H (hlen a)
    exact hs.trans (le_of_eq (by ring))
  intro L z
  let p := informationModel design P
  let q := informationModel design Q
  let cOpt := H * Λ * (1 + Λ) * δ
  let cπ := H * Λ * (1 + b) * δ
  have hg := gain_comparison p q sp sq cOpt B hsp hsq (error_bound sp.bias Λ hΛ hoscP) z
  have htotal : sp.gain ≤ gπ + ε + cOpt := by linarith
  have hscaled := mul_le_mul_of_nonneg_left htotal (show 0 ≤ (L : ℝ) by positivity)
  have drift (y : (e : E) → T e) :
      gπ - cπ + u y ≤ score (policyModel p π) u y () := by
    rw [policy_score]
    have h := average_upper p q π u cπ (error_bound u b hb hosc) y
    have hpoisson : gπ + u y = (π y).mean (score q u y) := heq y
    linarith
  have hblock := block_lower (policyModel p π) (fun _ => ()) u (gπ - cπ) (u z + B)
    (fun y => by linarith [hu y z]) drift L z
  rw [policy_block] at hblock
  dsimp [cOpt, cπ, p, Λ] at hscaled hblock
  linarith

#print axioms randomized_planning
#print axioms randomizedBlockReward_point
end RestlessMatchings.Planning
