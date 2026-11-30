import Statements.AverageSpan
import Proofs.Span
import Proofs.Discount
import Proofs.Horizon
import Proofs.FinitePlanner
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Group.Finset

namespace RestlessMatchings.Span
open Prediction BiasPerturbation Set Filter Topology
variable {E : Type} {S T : E → Type} [DecidableEq E]
variable [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
variable {A : Type} [Fintype A] [Nonempty A]

private theorem finite_obs (es : List E) : Finite (Observations S es) := by
  induction es with
  | nil => exact inferInstanceAs (Finite Unit)
  | cons e es ih => exact inferInstanceAs (Finite (S e × Observations S es))

private theorem next_cont (m : Model E S T) (edges : A → List E)
    (v : ℕ → Label T → ℝ) (h : Label T → ℝ) (hv : ∀ z, Tendsto (fun n => v n z) atTop (𝓝 (h z)))
    (z : Label T) (a : A) : Tendsto (fun n => ((process m edges).next z a).mean (v n))
      atTop (𝓝 (((process m edges).next z a).mean h)) := by
  let obs := Observations S (edges a)
  haveI : Finite obs := finite_obs (edges a)
  let p := productLaw (fun j => m.law j (z j)) (edges a)
  let upd := nextLabel (fun j => m.age j (z j)) m.record (edges a)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ev (x : obs) : ∀ᶠ n in atTop, dist (v n (upd x)) (h (upd x)) < ε/2 :=
    Metric.tendsto_nhds.mp (hv (upd x)) _ (half_pos hε)
  filter_upwards [eventually_all.mpr ev] with n hn
  rw [Real.dist_eq]
  exact (mean_close p (fun x => v n (upd x)) (fun x => h (upd x)) _
    (fun x => (hn x).le)).trans_lt (half_lt_self hε)

private theorem step_cont (m : Model E S T) (edges : A → List E)
    (v : ℕ → Label T → ℝ) (h : Label T → ℝ) (hv : ∀ z, Tendsto (fun n => v n z) atTop (𝓝 (h z)))
    {γ : ℕ → ℝ} {c : ℝ} (hg : Tendsto γ atTop (𝓝 c)) (z : Label T) :
    Tendsto (fun n => step m edges (γ n) (v n) z) atTop (𝓝 (step m edges c h z)) := by
  apply Tendsto.finset_sup'_nhds_apply
  intro a _
  exact tendsto_const_nhds.add (hg.mul (next_cont m edges v h hv z a))

private theorem reward_range (m : Model E S T) (edges : A → List E) (z : Label T) (a : A) :
    0 ≤ (process m edges).reward z a ∧ (process m edges).reward z a ≤ (edges a).length := by
  change 0 ≤ reward _ _ _ ∧ reward _ _ _ ≤ _
  generalize edges a = es
  induction es with
  | nil => simp [reward]
  | cons j es ih =>
    have t := mean_unit (m.law j (z j)) (m.bounded j)
    simp only [reward, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ] at ih ⊢
    constructor <;> linarith

private theorem step_mono (m : Model E S T) (edges : A → List E)
    {γ : ℝ} (hg : 0 ≤ γ) {v w : Label T → ℝ} (h : ∀ z, v z ≤ w z) (z : Label T) :
    step m edges γ v z ≤ step m edges γ w z := by
  apply Finset.sup'_le
  intro a ha
  apply le_trans _ (Finset.le_sup' _ ha)
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (((process m edges).next z a).mono _ _ h) hg)

/-- Bounded, monotone value iteration produces an exact discounted fixed point.
Convergence of the real expectations uses only the finitely many observations of an action. -/
private theorem discounted [Fintype E] (m : Model E S T) (edges : A → List E)
    (hn : ∀ a, (edges a).Nodup) (z₀ : Label T) {ρ γ H : ℝ} (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (hg : 0 ≤ γ) (hg' : γ < 1) (reset : ResetBound m ρ)
    (hH : ∀ a, ((edges a).length : ℝ) ≤ H) :
    ∃ V : Label T → ℝ, (∀ z, V z = step m edges γ V z) ∧
      (0 ≤ (1-γ)*V z₀ ∧ (1-γ)*V z₀ ≤ H) ∧
      (∀ z z', |V z - V z'| ≤ Fintype.card E * (1-ρ)⁻¹) ∧
      LabelOscillation V (1-ρ)⁻¹ := by
  let v := value m edges γ
  let a₀ : A := Classical.choice inferInstance
  have hH0 : 0 ≤ H := (Nat.cast_nonneg _).trans (hH a₀)
  let C := H/(1-γ)
  have den : 0 < 1-γ := sub_pos.mpr hg'
  have cancel : (1-γ)*C = H := by dsimp [C]; field_simp [den.ne']
  have mon (k : ℕ) : ∀ z, v k z ≤ v (k+1) z := by
    induction k with
    | zero =>
      intro z
      have hl := Finset.le_sup' (fun a => (process m edges).reward z a +
        γ * ((process m edges).next z a).mean (fun _ => 0)) (Finset.mem_univ a₀)
      apply le_trans _ hl
      simpa [v,value,Law.constant] using (reward_range m edges z a₀).1
    | succ k ih => exact step_mono m edges hg ih
  have hi (k : ℕ) : ∀ z, v k z ≤ C := by
    induction k with
    | zero => exact fun _ => div_nonneg hH0 den.le
    | succ k ih =>
      intro z
      change step m edges γ (v k) z ≤ C
      unfold step
      apply Finset.sup'_le
      intro a _
      have he := ((process m edges).next z a).mono (v k) (fun _ => C) ih
      rw [Law.constant] at he
      have hrew := (reward_range m edges z a).2.trans (hH a)
      change (process m edges).reward z a + γ * ((process m edges).next z a).mean (v k) ≤ C
      linarith [mul_le_mul_of_nonneg_left he hg]
  let V := fun z => ⨆ n, v n z
  have conv (z : Label T) : Tendsto (fun n => v n z) atTop (𝓝 (V z)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => mon k z)
      ⟨C, fun _ ⟨k,hk⟩ => hk ▸ hi k z⟩
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro z
    exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (conv z))
      (step_cont m edges v V conv (γ := fun _ => γ) tendsto_const_nhds z)
  · have hn0 : 0 ≤ V z₀ := le_of_tendsto_of_tendsto' tendsto_const_nhds (conv z₀)
        (fun n => (monotone_nat_of_le_succ (fun k => mon k z₀)) (Nat.zero_le n))
    have hC := le_of_tendsto_of_tendsto' (conv z₀) tendsto_const_nhds (fun n => hi n z₀)
    exact ⟨mul_nonneg den.le hn0, (mul_le_mul_of_nonneg_left hC den.le).trans_eq cancel⟩
  · intro z z'
    exact le_of_tendsto_of_tendsto' ((conv z).sub (conv z')).abs tendsto_const_nhds
      (fun n => (finiteValueSpan m edges ρ γ hr hr' hg hg'.le reset hn n).2 z z')
  · intro i z z' hz
    apply le_of_tendsto_of_tendsto' ((conv z).sub (conv z')).abs tendsto_const_nhds
    intro n
    simpa only [mul_one] using (finiteValueSpan m edges ρ γ hr hr' hg hg'.le reset hn n).1
      i z z' 1 zero_le_one hz (close_one m i _ _)

private theorem step_shift (m : Model E S T) (edges : A → List E) (γ c : ℝ)
    (h : Label T → ℝ) (z : Label T) :
    step m edges γ (fun y => h y+c) z = step m edges γ h z + γ*c := by
  unfold step
  rw [Finset.sup'_add]
  congr 1
  funext a
  rw [((process m edges).next z a).add h (fun _ => c), Law.constant]
  ring

/-- Countable-label vanishing-discount argument for the matching process. -/
theorem averageSpan [Fintype E] [Countable (Label T)] (m : Model E S T) (edges : A → List E)
    (hn : ∀ a, (edges a).Nodup) (z₀ : Label T) {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (reset : ResetBound m ρ) :
    ∃ (g : ℝ) (h : Label T → ℝ), (∀ z, g+h z = step m edges 1 h z) ∧
      (∀ z z', |h z - h z'| ≤ Fintype.card E * (1-ρ)⁻¹) ∧ LabelOscillation h (1-ρ)⁻¹ := by
  classical
  let γ := fun n : ℕ => 1 - 1 / ((n:ℝ)+1)
  have hγ (n : ℕ) : 0 ≤ γ n ∧ γ n < 1 := by
    dsimp [γ]
    have hp : 0 < (n:ℝ)+1 := by positivity
    exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])),
      sub_lt_self _ (one_div_pos.mpr hp)⟩
  have limγ : Tendsto γ atTop (𝓝 1) := by
    simpa [γ] using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  let H : ℝ := Fintype.card E
  let B := H * (1-ρ)⁻¹
  choose V fixed gain span localBound using fun n =>
    discounted m edges hn z₀ hr hr' (hγ n).1 (hγ n).2 reset
      (H := H) (fun a => Nat.cast_le.mpr (hn a).length_le_card)
  let v := fun n z => V n z + (-V n z₀)
  let G := fun n => (1-γ n)*V n z₀
  have centered (n : ℕ) (z : Label T) : G n+v n z = step m edges (γ n) (v n) z := by
    dsimp only [v,G]
    rw [step_shift, ← fixed]
    ring
  let u : ℕ → Option (Label T) → ℝ := fun n i => i.elim (G n) (v n)
  let box : Option (Label T) → Set ℝ := fun i => i.elim (Icc 0 H) (fun _ => Icc (-B) B)
  have hc : IsCompact (pi univ box) := isCompact_univ_pi (by
    intro i
    cases i <;> exact isCompact_Icc)
  have hin (n : ℕ) : u n ∈ pi univ box := by
    intro i _
    cases i with
    | none => exact gain n
    | some z => exact abs_le.mp (span n z z₀)
  obtain ⟨w, _, φ, hφ, conv⟩ := hc.tendsto_subseq hin
  have hg : Tendsto (fun n => G (φ n)) atTop (𝓝 (w none)) := tendsto_pi_nhds.mp conv none
  have hh (z : Label T) : Tendsto (fun n => v (φ n) z) atTop (𝓝 (w (some z))) :=
    tendsto_pi_nhds.mp conv (some z)
  refine ⟨w none, fun z => w (some z), ?_, ?_, ?_⟩
  · intro z
    exact tendsto_nhds_unique_of_eventuallyEq (hg.add (hh z))
      (step_cont m edges _ _ hh (limγ.comp hφ.tendsto_atTop) z)
      (Eventually.of_forall fun n => centered (φ n) z)
  · intro z z'
    apply le_of_tendsto_of_tendsto' ((hh z).sub (hh z')).abs tendsto_const_nhds
    intro n
    simpa [v] using span (φ n) z z'
  · intro i z z' hz
    apply le_of_tendsto_of_tendsto' ((hh z).sub (hh z')).abs tendsto_const_nhds
    intro n
    simpa [v] using localBound (φ n) i z z' hz

instance countableEdgeLabel {X : Type} [Countable X] : Countable (MainRegret.Label X) := by
  let encode : MainRegret.Label X → Option X × ℕ
    | .unseen t => (none,t)
    | .seen x t => (some x,t)
  exact Function.Injective.countable (f := encode) (by
    intro x y
    cases x <;> cases y <;> simp [encode])

/-- Attainment of the finite action maximum yields an actual optimal selector
at every finite horizon. Its value is definitionally the Bellman recursion. -/
noncomputable def canonicalOptimum (m : Model E S T) (edges : A → List E) :
    Horizon.Optimum (process m edges) := by
  let score := fun n z a => Horizon.backup (process m edges) (value m edges 1 n) z a
  have att (n : ℕ) (z : Label T) : ∃ a, value m edges 1 (n+1) z = score n z a := by
    obtain ⟨a,_,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (score n z)
    exact ⟨a, by simpa [value,step,score,Horizon.backup] using eq⟩
  exact {
    value := value m edges 1
    select := fun n z => (att n z).choose
    zero := fun _ => rfl
    equality := fun n z => (att n z).choose_spec
    upper := fun n z a => by
      simpa only [value,step,score,Horizon.backup,one_mul] using Finset.le_sup' (score n z) (Finset.mem_univ a) }

private theorem stationary_bound (m : Model E S T) (edges : A → List E)
    (g B : ℝ) (h : Label T → ℝ) (eqn : ∀ z, g+h z = step m edges 1 h z)
    (span : ∀ z z', |h z-h z'| ≤ B) :
    ∃ π : Label T → A, ∀ n z, |Horizon.rollout (process m edges) (fun _ => π) n z - n*g| ≤ B := by
  let p := process m edges
  have att (z : Label T) : ∃ a, g+h z = Horizon.backup p h z a := by
    obtain ⟨a,_,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a => Horizon.backup p h z a)
    exact ⟨a, (eqn z).trans (by simpa [step,Horizon.backup,p] using eq)⟩
  choose π best using att
  let J := Horizon.rollout p (fun _ => π)
  refine ⟨π, fun n z₀ => ?_⟩
  have bound (k : ℕ) : ∀ z, |J k z - (h z + ((k:ℝ)*g-h z₀))| ≤ B := by
    induction k with
    | zero =>
      intro z
      simpa [J,Horizon.rollout,sub_eq_add_neg] using span z₀ z
    | succ k ih =>
      intro z
      let ν := p.next z (π z)
      have he := mean_close ν (J k) (fun y => h y + ((k:ℝ)*g-h z₀)) B ih
      rw [ν.add h (fun _ => (k:ℝ)*g-h z₀), ν.constant] at he
      have opt := best z
      change g+h z = p.reward z (π z) + ν.mean h at opt
      change |(p.reward z (π z) + ν.mean (J k)) - (h z + ((k+1:ℕ)*g - h z₀))| ≤ B
      push_cast
      apply le_of_eq_of_le _ he
      congr 1
      linarith
  change |J n z₀ - n*g| ≤ B
  simpa only [show h z₀ + (↑n * g - h z₀) = ↑n * g by ring] using bound n z₀

theorem observationIndexedBiasSpan : ObservationIndexedBiasSpan := by
  intro E _ _ S _ _ A _ _ edges hn P μ r hr ρ hp hp' row
  let m := FinitePlanner.model P μ r hr id
  obtain ⟨g,h,eqn,span,osc⟩ := averageSpan m edges hn (fun _ => .unseen 0) hp hp'
    (FinitePlanner.uncappedReset P μ r hr ρ hp row)
  have bridge (opt : Horizon.Optimum (process m edges)) := Horizon.biasBridge _ opt g _ h
    (fun z a => by
      rw [eqn]
      simpa only [step,Horizon.backup,one_mul] using Finset.le_sup'
        (fun a => (process m edges).reward z a + 1 * ((process m edges).next z a).mean h)
        (Finset.mem_univ a))
    (fun z z' => (abs_le.mp (span z z')).2)
  exact ⟨g,h,eqn,span,osc,bridge,bridge (canonicalOptimum m edges),stationary_bound m edges g _ h eqn span⟩

#print axioms observationIndexedBiasSpan
end RestlessMatchings.Span
