import Statements.FinitePlanner
import Proofs.Span
import Proofs.Capping
import Proofs.Horizon
import Mathlib.Tactic.Positivity

namespace RestlessMatchings.FinitePlanner
open Prediction MainRegret BiasPerturbation
noncomputable section

private theorem age_seen {S : Type} (x : S) (t k : ℕ) :
    age^[k] (.seen x t) = .seen x (t+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem universal {S : Type} (μ ν : Law S) : TVLe μ ν 1 := by
  intro f hf
  obtain ⟨h₁,h₂⟩ := mean_unit μ hf
  obtain ⟨h₃,h₄⟩ := mean_unit ν hf
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cappedReset {E : Type} {S : E → Type} [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    (Q : Kernel S) (prior : (e : E) → Law (S e)) (r : (e : E) → S e → ℝ)
    (hr : ∀ e, UnitTest (r e)) (ρ : ℝ) (D : ℕ) (hρ : 0 ≤ ρ) (hD : 0 < D)
    (rows : ∀ e x y, TVLe (Q e x) (Q e y) ρ) :
    Span.ResetBound (model Q prior r hr (fun t => min t D)) ρ := by
  intro i x y k
  change TVLe ((model Q prior r hr (fun t => min t D)).law i (age^[k] (.seen x 1)))
    ((model Q prior r hr (fun t => min t D)).law i (age^[k] (.seen y 1))) ρ
  rw [age_seen,age_seen]
  change TVLe (predict (Q i) (Law.point x) (min (1+k) D))
    (predict (Q i) (Law.point y) (min (1+k) D)) ρ
  generalize hn : min (1+k) D = n
  cases n with
  | zero => omega
  | succ n =>
    have hc := contracts_of_row_diameter (Q i) ρ hρ (rows i)
    simpa only [mul_one, predict] using hc _ _ 1
      (universal (predict (Q i) (Law.point x) n) (predict (Q i) (Law.point y) n))

theorem uncappedReset {E : Type} {S : E → Type} [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    (P : Kernel S) (prior : (e : E) → Law (S e)) (r : (e : E) → S e → ℝ)
    (hr : ∀ e, UnitTest (r e)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (rows : ∀ e x y, TVLe (P e x) (P e y) ρ) :
    Span.ResetBound (model P prior r hr id) ρ := by
  intro i x y k
  change TVLe ((model P prior r hr id).law i (age^[k] (.seen x 1)))
    ((model P prior r hr id).law i (age^[k] (.seen y 1))) ρ
  rw [age_seen,age_seen]
  change TVLe (predict (P i) (Law.point x) (1+k)) (predict (P i) (Law.point y) (1+k)) ρ
  rw [Nat.add_comm 1 k]
  have hc := contracts_of_row_diameter (P i) ρ hρ (rows i)
  simpa only [predict, mul_one] using hc _ _ 1
    (universal (predict (P i) (Law.point x) k) (predict (P i) (Law.point y) k))

theorem value_eq {E : Type} [DecidableEq E] {S T : E → Type}
    {A : Type} [Fintype A] [Nonempty A] (m : Span.Model E S T) (edges : A → List E)
    (v : Horizon.Optimum (Span.process m edges)) (n : ℕ) :
    v.value n = Span.value m edges 1 n := by
  induction n with
  | zero => funext z; exact v.zero z
  | succ n ih =>
    funext z
    change v.value (n+1) z = Finset.univ.sup' Finset.univ_nonempty _
    apply le_antisymm
    · rw [v.equality]
      apply le_trans _ (Finset.le_sup' _ (Finset.mem_univ (v.select n z)))
      simp only [Horizon.backup, ih, one_mul, le_refl]
    · apply Finset.sup'_le
      intro a _
      simpa only [Horizon.backup, ih, one_mul] using v.upper n z a

theorem cappedBlockComparison : CappedBlockComparison := by
  intro E _ _ S _ _ A _ _ edges H nodup length P Q prior r hr ρ Δ D T hρ hlt hΔ hD hcap rows err
  let p := model P prior r hr id
  let q := model Q prior r hr (fun t => min t D)
  let Λ := (1-ρ)⁻¹
  have hΛ : 0 ≤ Λ := inv_nonneg.mpr (sub_nonneg.mpr hlt.le)
  have hpow := pow_nonneg hρ D
  have hd : 0 ≤ Λ*Δ+ρ^D := by positivity
  have hreset := cappedReset Q prior r hr ρ D hρ hD rows
  dsimp only
  intro vp vq L z hL
  have score (n : ℕ) (w : Span.Label (fun e => Label (S e))) (a : A) :
      |Horizon.backup (Span.process p edges) (vq.value n) w a -
        Horizon.backup (Span.process q edges) (vq.value n) w a| ≤ H*(1+Λ)*(Λ*Δ+ρ^D) := by
    have hs := (Span.finiteValueSpan q edges ρ 1 hρ hlt zero_le_one le_rfl hreset nodup n).1
    have osc : LabelOscillation (vq.value n) Λ := by
      rw [value_eq q edges vq]
      intro i z z' hagree
      simpa only [mul_one] using hs i z z' 1 zero_le_one hagree (fun _ => universal _ _)
    have hpq (e : E) : TVLe (p.law e (w e)) (q.law e (w e)) (Λ*Δ+ρ^D) := by
      cases he : w e with
      | unseen t => exact (Capping.predictionError (P e) (Q e) (prior e) ρ Δ hρ hlt hΔ
          (rows e) (err e) t D).2
      | seen x t => exact (Capping.predictionError (P e) (Q e) (Law.point x) ρ Δ hρ hlt hΔ
          (rows e) (err e) t D).2
    have bound := matching_score_difference _ _ _ hd hpq (fun e => age (w e))
      (fun _ x => Label.seen x 1) (vq.value n) Λ hΛ osc r hr (edges a) H (length a)
    let rp := (Span.process p edges).reward w a
    let rq := (Span.process q edges).reward w a
    let cp := ((Span.process p edges).next w a).mean (vq.value n)
    let cq := ((Span.process q edges).next w a).mean (vq.value n)
    change |rp+cp-(rq+cq)| ≤ _
    change |rp-rq|+|cp-cq| ≤ _ at bound
    calc
      _ = |(rp-rq)+(cp-cq)| := by congr 1 <;> ring
      _ ≤ _ := (abs_add_le _ _).trans bound
  have comp := (Horizon.finitePlanningComparison _ _ vp vq _ score L z).2
  have trunc : (L : ℝ)*ρ^D ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) hpow).trans hcap
  have num := mul_le_mul_of_nonneg_left trunc
    (show 0 ≤ 2*(H:ℝ)*(1+Λ) by positivity)
  change _ ≤ 2*L*H*(Λ+Λ^2)*Δ+2*H*(1+Λ)
  linarith only [comp,num]

#print axioms cappedBlockComparison
end
end RestlessMatchings.FinitePlanner
