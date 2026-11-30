import Statements.BPMModel

namespace RestlessMatchings.Planning.BPM

open RestlessMatchings.Prediction RestlessMatchings.BiasPerturbation
open scoped BigOperators
noncomputable section

structure Prices {E : Type} (S : E → Type) where
  w : E → ℝ
  v : (e : E) → S e → ℝ
  drift : (e : E) → S e → ℝ
  factor : (e : E) → S e → ℕ → ℝ
  threshold : (e : E) → S e → ℕ

namespace Prices
variable {E U V : Type} [Fintype E] [DecidableEq E] {S : E → Type}

def good (p : Prices S) (z : Labels S) : Finset E :=
  Finset.univ.filter fun e => 0 < p.w e ∧ p.drift e (z e).1 < 0

def eligible (p : Prices S) (z : Labels S) : Finset E :=
  Finset.univ.filter fun e => 0 < p.w e ∧
    (p.drift e (z e).1 < 0 ∨ p.threshold e (z e).1 ≤ age z e)

def Valid (p : Prices S) (left : E → U) (right : E → V) (z : Labels S) : Prop :=
  Matching left right (p.good z) ∧ ∀ e ∈ p.good z, (z e).2 = 0

def lowerLocal (p : Prices S) (ch : Channels E S) (e : E) (x : S e × ℕ) : ℝ :=
  if 0 < p.w e then p.v e x.1 +
    p.w e * (((min (x.2 + 1) (p.threshold e x.1) : ℕ) : ℝ) - 1) - ch.reward e x.1 else 0

end Prices

/-- A choice of maximal completion with optional additional rewards. The
transition semantics are explicit in `model`: padding does not reset the
retained observation kernels. A separately play-triggered kernel requires
an additional argument to identify this with a physically padded policy. -/
structure Schedule {E U V : Type} [Fintype E] [DecidableEq E] {S : E → Type}
    (p : Prices S) (left : E → U) (right : E → V) where
  choose : {z : Labels S // p.Valid left right z} → Finset E
  pad : {z : Labels S // p.Valid left right z} → Finset E
  maximal : ∀ z, MaximalMatching left right (p.eligible z.val) (choose z)
  serve_good : ∀ z, p.good z.val ⊆ choose z
  pad_contains : ∀ z, choose z ⊆ pad z
  pad_matching : ∀ z, Matching left right (pad z)

structure LocalRules {U V E : Type} {S : E → Type} (ch : Channels E S) (p : Prices S)
    (left : E → U) (right : E → V) (pL : U → ℝ) (pR : V → ℝ) : Prop where
  w_nonneg : ∀ e, 0 ≤ p.w e
  v_nonneg : ∀ e k, 0 ≤ p.v e k
  monotone : ∀ e k, MonotoneOn (p.factor e k) (Set.Ici 1)
  model_drift : ∀ e k n, 1 ≤ n → (ch.row e k n).mean (p.v e) - p.v e k =
    p.factor e k n * p.drift e k
  feasible : ∀ e k n, 1 ≤ n → ch.reward e k + p.factor e k n * p.drift e k ≤
    pL (left e) + pR (right e) + n * p.w e
  threshold_pos : ∀ e k, 1 ≤ p.threshold e k
  tight : ∀ e k, 0 < p.w e → pL (left e) + pR (right e) + p.threshold e k * p.w e =
    ch.reward e k + p.factor e k (p.threshold e k) * p.drift e k
  good_threshold : ∀ e k, 0 < p.w e → p.drift e k < 0 → p.threshold e k = 1

namespace Schedule
variable {U V E : Type} [Fintype E] [DecidableEq E] {S : E → Type}
variable {p : Prices S} {left : E → U} {right : E → V}

private theorem update_cases (z : Labels S) (es : List E) (obs : Observations S es) (e : E) :
    (e ∈ es → (nextLabel (aged z) (fun _ x => (x,0)) es obs e).2 = 0) ∧
    (e ∉ es → nextLabel (aged z) (fun _ x => (x,0)) es obs e = aged z e) := by
  induction es with
  | nil => simp [nextLabel]
  | cons i es ih =>
    rcases obs with ⟨x,xs⟩
    by_cases h : e = i
    · subst i; simp [nextLabel]
    · simpa [nextLabel, h, Function.update_of_ne h] using ih xs

theorem after_valid (s : Schedule p left right) (z) (obs : Observations S (s.choose z).toList) :
    p.Valid left right (after z.val (s.choose z) obs) := by
  let mc := s.choose z
  let z' := after z.val mc obs
  have idle (e : E) (he : e ∉ mc) : z' e = aged z.val e := by
    exact (update_cases z.val mc.toList obs e).2 (by simpa using he)
  have covered : p.good z' ⊆ mc := by
    intro e he
    by_contra hn
    have hnew : 0 < p.w e ∧ p.drift e (z' e).1 < 0 := (Finset.mem_filter.mp he).2
    rw [idle e hn] at hnew
    exact hn (s.serve_good z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew⟩))
  refine ⟨⟨fun x hx y hy h => (s.maximal z).2.1.1 x (covered hx) y (covered hy) h,
    fun x hx y hy h => (s.maximal z).2.1.2 x (covered hx) y (covered hy) h⟩, ?_⟩
  intro e he
  exact (update_cases z.val mc.toList obs e).1 (by simpa using covered he)

def model (s : Schedule p left right) (ch : Channels E S) :
    Model {z : Labels S // p.Valid left right z} Unit where
  reward z _ := ∑ e ∈ s.pad z, (ch.predictive z.val e).mean (ch.reward e)
  next z _ := (productLaw (ch.predictive z.val) (s.choose z).toList).map
    fun obs => ⟨after z.val (s.choose z) obs, s.after_valid z obs⟩

end Schedule

/-- Average reward for the implemented scheduling rule after clearing. The
upper process ranges over all its feasible matching actions. The BPM lower
process serves good edges, chooses a maximal extension, receives padded
rewards, and updates its virtual history using its retained edges only. -/
def SchedulerFactorStatement : Prop :=
  ∀ {U V E A : Type} [Fintype U] [Fintype V] [Fintype E] [DecidableEq U] [DecidableEq V]
    [DecidableEq E] {S : E → Type} [∀ e, Fintype (S e)]
    (ch : Channels E S) (acts : A → Finset E) (left : E → U) (right : E → V)
    (p : Prices S) (pL : U → ℝ) (pR : V → ℝ) (s : Schedule p left right) (ε η : ℝ),
    (∀ a, Matching left right (acts a)) → (∀ u, 0 ≤ pL u) → (∀ v, 0 ≤ pR v) →
    LocalRules ch p left right pL pR → 0 ≤ ε → η ≤ ε / (4 + ε) →
    residualNorm left right p.w pL pR ≤ η * ∑ e, p.w e →
    ∀ z y, optimalAverage (ch.model acts) z ≤
      (3 + ε) * selectorAverage (s.model ch) (fun _ => ()) y

end
end RestlessMatchings.Planning.BPM
