import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Statements.BiasPerturbation
import Mathlib.Logic.Relation

namespace RestlessMatchings.Planning

open scoped BigOperators
noncomputable section

open RestlessMatchings.Prediction RestlessMatchings.BiasPerturbation

/-- `Z` represents pre-action labels and `A` represents feasible matchings. -/
structure Model (Z A : Type) where
  reward : Z → A → ℝ
  next : Z → A → Law Z

def score {Z A : Type} (m : Model Z A) (h : Z → ℝ) (z : Z) (a : A) : ℝ :=
  m.reward z a + (m.next z a).mean h

/-- The average-reward Bellman equation, with an attaining stationary selector. -/
structure Solution {Z A : Type} (m : Model Z A) where
  gain : ℝ
  bias : Z → ℝ
  select : Z → A
  upper : ∀ z a, score m bias z a ≤ gain + bias z
  attain : ∀ z, gain + bias z = score m bias z (select z)

/-- An upper bound for the reward plus bias-kernel error in `c♯(P,Q)`. -/
def Within {Z A : Type} (p q : Model Z A) (h : Z → ℝ) (c : ℝ) : Prop :=
  ∀ z a, |p.reward z a - q.reward z a| +
    |(p.next z a).mean h - (q.next z a).mean h| ≤ c

def SpanAtMost {Z : Type} (h : Z → ℝ) (B : ℝ) : Prop :=
  ∀ x y, h x - h y ≤ B

/-- Expected cumulative reward under the indicated model and stationary policy. -/
def blockReward {Z A : Type} (m : Model Z A) (π : Z → A) : ℕ → Z → ℝ
  | 0, _ => 0
  | n + 1, z => score m (blockReward m π n) z (π z)

/-- Paper Lemma “Plug-in policy transfer”, relative to the two ACOE solutions
and their span and perturbation bounds. -/
def TransferStatement : Prop :=
  ∀ {Z A : Type} (p q : Model Z A) (sp : Solution p) (sq : Solution q)
    (c B : ℝ), SpanAtMost sp.bias B → SpanAtMost sq.bias B →
    Within p q sp.bias c → Within p q sq.bias c → ∀ (L : ℕ) (z : Z),
      L * sp.gain - blockReward p sq.select L z ≤ 2 * L * c + B

/-- Exploitation-block statement from the appendix. The two `Within` premises
are the optimal-bias and policy-bias bounds obtained by substituting the
selected observation laws one at a time. -/
def ApproximateBlockStatement : Prop :=
  ∀ {Z A : Type} (p q : Model Z A) (sp : Solution p) (sq : Solution q)
    (π : Z → A) (gπ : ℝ) (u : Z → ℝ) (B ε H Λ b δ : ℝ),
    SpanAtMost sp.bias B → SpanAtMost sq.bias B → SpanAtMost u B →
    sq.gain - ε ≤ gπ → (∀ z, gπ + u z = score q u z (π z)) →
    Within p q sp.bias (H * Λ * (1 + Λ) * δ) →
    Within p q u (H * Λ * (1 + b) * δ) →
    ∀ (L : ℕ) (z : Z), L * sp.gain - blockReward p π L z ≤
      B + L * ε + L * H * Λ * (2 + Λ + b) * δ

/-- Data shared by the true and fitted information-state models. `selected`
enumerates the edges of a feasible matching. `ageBase` applies deterministic
aging, and `record` converts a new observation to its fresh edge coordinate. -/
structure InformationDesign (E A : Type) (S T : E → Type) where
  selected : A → List E
  start : ((e : E) → T e) → (e : E) → Law (S e)
  age : ((e : E) → T e) → E → ℕ
  reward : (e : E) → S e → ℝ
  ageBase : ((e : E) → T e) → (e : E) → T e
  record : (e : E) → S e → T e

def informationModel {E A : Type} [DecidableEq E] {S T : E → Type}
    (design : InformationDesign E A S T) (P : (e : E) → S e → Law (S e)) :
    Model ((e : E) → T e) A where
  reward z a := Prediction.reward (fun e => predict (P e) (design.start z e) (design.age z e))
    design.reward (design.selected a)
  next z a := (productLaw (fun e => predict (P e) (design.start z e) (design.age z e))
    (design.selected a)).map (nextLabel (design.ageBase z) design.record (design.selected a))

/-- Appendix proposition, using the paper's matching observation law and
maximum row-TV bound. The optimal ACOE solutions and their oscillation
estimates are the conclusions used from the bias-span lemma. -/
def ApproximatePlanningStatement : Prop :=
  ∀ {E A : Type} [DecidableEq E] {S T : E → Type} [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    (design : InformationDesign E A S T) (P Q : (e : E) → S e → Law (S e))
    (H : ℕ) (ρ δ : ℝ), 0 ≤ ρ → ρ < 1 → 0 ≤ δ →
    (∀ e x y, TVLe (Q e x) (Q e y) ρ) → (∀ e x, TVLe (P e x) (Q e x) δ) →
    (∀ e, UnitTest (design.reward e)) → (∀ a, (design.selected a).length ≤ H) →
    let p := informationModel design P
    let q := informationModel design Q
    let Λ := (1 - ρ)⁻¹
    ∀ (sp : Solution p) (sq : Solution q) (π : ((e : E) → T e) → A)
      (gπ : ℝ) (u : ((e : E) → T e) → ℝ) (B ε b : ℝ),
      SpanAtMost sp.bias B → LabelOscillation sp.bias Λ → SpanAtMost sq.bias B →
      SpanAtMost u B → 0 ≤ b → LabelOscillation u b →
      sq.gain - ε ≤ gπ → (∀ z, gπ + u z = score q u z (π z)) →
      ∀ (L : ℕ) (z : (e : E) → T e),
        L * sp.gain - blockReward p π L z ≤ B + L * ε + L * H * Λ * (2 + Λ + b) * δ

/-- The negative-drift clause of the local thresholds lemma, given a tight integer age. -/
def NegativeThresholdStatement : Prop :=
  ∀ (f : ℕ → ℝ) (w c r drift : ℝ) (t : ℕ), Monotone f →
    0 < w → drift < 0 → 1 ≤ t → r + f 1 * drift ≤ c + w →
    c + t * w = r + f t * drift → t = 1

/-- Support propagation for the finite-endpoint local occupation LP. An
optimal primal/dual pair supplies the positive primal objective and zero
weighted complementary slack. Strong connectivity is expressed by paths of
arcs whose transition probability is positive at every candidate age. -/
def TightStateStatement : Prop :=
  ∀ {S D : Type} [Fintype S] [Fintype D] (x slack : S → D → ℝ)
    (K : S → D → S → ℝ) (r : S → ℝ) (c : ℝ),
    (∀ k t, 0 ≤ x k t) → (∀ k t j, 0 ≤ K k t j) → (∀ k t, 0 ≤ slack k t) →
    (∀ j, (∑ t, x j t) = ∑ i, ∑ t, x i t * K i t j) →
    (∀ i j, Relation.ReflTransGen (fun k l => ∀ t, 0 < K k t l) i j) →
    0 < (∑ k, ∑ t, (r k - c) * x k t) → (∑ k, ∑ t, x k t * slack k t) = 0 →
    ∀ k, ∃ t, 0 < x k t ∧ slack k t = 0

/-- The local threshold conclusion for any attaining primal/dual pair.
Here `D` indexes the candidate integer endpoints of the planner's finite LP. -/
def LocalThresholdsFromOptima : Prop :=
  ∀ {S D : Type} [Fintype S] [Fintype D] (age : D → ℕ) (first : D)
    (r v drift : S → ℝ) (f : S → ℕ → ℝ) (K : S → D → S → ℝ)
    (x : S → D → ℝ) (c w : ℝ),
    age first = 1 → (∀ t, 1 ≤ age t) → (∀ k, Monotone (f k)) →
    (∀ k t, 0 ≤ x k t) → (∀ k t j, 0 ≤ K k t j) →
    (∀ i j, Relation.ReflTransGen (fun k l => ∀ t, 0 < K k t l) i j) →
    (∀ j, (∑ t, x j t) = ∑ i, ∑ t, x i t * K i t j) →
    (∑ k, ∑ t, (age t : ℝ) * x k t) ≤ 1 →
    (∀ k t, (∑ j, K k t j * v j) - v k = f k (age t) * drift k) →
    (∀ k t, r k + f k (age t) * drift k ≤ c + (age t : ℝ) * w) →
    (∑ k, ∑ t, (r k - c) * x k t) = w → 0 < w →
    ∀ k, ∃ t,
      c + (age t : ℝ) * w = r k + f k (age t) * drift k ∧
      (∀ s, c + (age s : ℝ) * w = r k + f k (age s) * drift k → age t ≤ age s) ∧
      (drift k < 0 → age t = 1)

/-- The maximum allowed relative balance residual in the known-model theorem. -/
def ResidualFactorStatement : Prop :=
  ∀ ε η : ℝ, 0 ≤ ε → η ≤ ε / (4 + ε) → (3 + η) / (1 - η) ≤ 3 + ε

/-- Normalizing the total absolute price residual xi by the total edge
price B is sufficient for the stated multiplicative approximation. -/
def ApproximationFromResidual : Prop :=
  ∀ B ξ η ε gOpt gBPM : ℝ, 0 ≤ B → 0 ≤ ε → η ≤ ε / (4 + ε) →
    ξ ≤ η * B → gOpt ≤ 3 * B + ξ → B - ξ ≤ gBPM → gOpt ≤ (3 + ε) * gBPM

/-- The upper bound from summing the balanced prices over both sides of a bipartite graph.
The maps give the two endpoints of each edge, including on an incomplete graph. -/
def EndpointAccountingStatement : Prop :=
  ∀ {U V E : Type} [Fintype U] [Fintype V] [Fintype E] [DecidableEq U] [DecidableEq V]
    (left : E → U) (right : E → V) (w : E → ℝ),
    (∑ u : U, ∑ e : E, if left e = u then w e else 0) +
    (∑ v : V, ∑ e : E, if right e = v then w e else 0) = 2 * ∑ e : E, w e

def DistinctEndpoints {E X : Type} (f : E → X) (M : Finset E) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, f x = f y → x = y

def Matching {U V E : Type} (left : E → U) (right : E → V) (M : Finset E) : Prop :=
  DistinctEndpoints left M ∧ DistinctEndpoints right M

/-- Local maximality among eligible edges, stated in terms of adding a single edge. -/
def MaximalMatching {U V E : Type} [DecidableEq E]
    (left : E → U) (right : E → V) (eligible M : Finset E) : Prop :=
  M ⊆ eligible ∧ Matching left right M ∧
    ∀ e ∈ eligible, e ∉ M → ¬ Matching left right (insert e M)

/-- With balanced prices the covered endpoints pay for every good-or-ready edge. -/
def CoveredPriceStatement : Prop :=
  ∀ {U V E : Type} [Fintype E] [DecidableEq U] [DecidableEq V] [DecidableEq E]
    (left : E → U) (right : E → V) (w : E → ℝ) (eligible M : Finset E),
    (∀ e, 0 ≤ w e) → MaximalMatching left right eligible M →
    (∑ e ∈ eligible, w e) ≤
      (∑ u ∈ M.image left, ∑ e : E, if left e = u then w e else 0) +
      (∑ v ∈ M.image right, ∑ e : E, if right e = v then w e else 0)

/-- The expected reward and potential drift of a selected edge. For a good
state, consecutive service after initialization also gives actual age one. -/
def SelectedCreditStatement : Prop :=
  ∀ (f : ℕ → ℝ) (c w r d : ℝ) (t y : ℕ), Monotone f → 1 ≤ t →
    c + (t : ℝ) * w = r + f t * d →
    ((d < 0 ∧ t = 1 ∧ y = 1) ∨ (0 ≤ d ∧ t ≤ y)) →
    c + w ≤ r + f y * d - w * ((min y t : ℕ) - (1 : ℝ))

def vertexPrice {E X : Type} [Fintype E] [DecidableEq X]
    (f : E → X) (w : E → ℝ) (v : X) : ℝ :=
  ∑ e : E, if f e = v then w e else 0

/-- Inequality (gmsdrift3), after charging selected and nonready edges.
`credit e` is the charged reward plus expected potential drift of edge e. -/
def SlotDriftStatement : Prop :=
  ∀ {U V E : Type} [Fintype E] [DecidableEq U] [DecidableEq V] [DecidableEq E]
    (left : E → U) (right : E → V) (w credit : E → ℝ) (eligible M : Finset E),
    (∀ e, 0 ≤ w e) → MaximalMatching left right eligible M →
    (∀ e ∈ M, vertexPrice left w (left e) + vertexPrice right w (right e) + w e ≤ credit e) →
    (∀ e ∈ eligible, e ∉ M → 0 ≤ credit e) →
    (∀ e, e ∉ eligible → w e ≤ credit e) →
    (∑ e, w e) ≤ ∑ e, credit e

end
end RestlessMatchings.Planning
