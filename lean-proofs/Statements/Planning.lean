import Mathlib

namespace RestlessMatchings.Planning

/-- A finite distribution on successors. The information-label type itself may be infinite. -/
structure Law (Z : Type) where
  support : Finset Z
  mass : Z → ℝ
  nonneg : ∀ z ∈ support, 0 ≤ mass z
  total : ∑ z ∈ support, mass z = 1

def Law.expect {Z : Type} (p : Law Z) (h : Z → ℝ) : ℝ :=
  ∑ y ∈ p.support, p.mass y * h y

/-- `Z` represents pre-action labels and `A` represents feasible matchings. -/
structure Model (Z A : Type) where
  reward : Z → A → ℝ
  next : Z → A → Law Z

def score {Z A : Type} (m : Model Z A) (h : Z → ℝ) (z : Z) (a : A) : ℝ :=
  m.reward z a + (m.next z a).expect h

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
    |(p.next z a).expect h - (q.next z a).expect h| ≤ c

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

/-- The negative-drift clause of the local thresholds lemma, given a tight integer age. -/
def NegativeThresholdStatement : Prop :=
  ∀ (f : ℕ → ℝ) (w c r drift : ℝ) (t : ℕ), Monotone f →
    0 < w → drift < 0 → 1 ≤ t → r + f 1 * drift ≤ c + w →
    c + t * w = r + f t * drift → t = 1

/-- The maximum allowed relative balance residual in the known-model theorem. -/
def ResidualFactorStatement : Prop :=
  ∀ ε η : ℝ, 0 ≤ ε → η ≤ ε / (4 + ε) → (3 + η) / (1 - η) ≤ 3 + ε

/-- The upper bound from summing the balanced prices over both sides of a bipartite graph.
The maps give the two endpoints of each edge, including on an incomplete graph. -/
def EndpointAccountingStatement : Prop :=
  ∀ {U V E : Type} [Fintype U] [Fintype V] [Fintype E] [DecidableEq U] [DecidableEq V]
    (left : E → U) (right : E → V) (w : E → ℝ),
    (∑ u : U, ∑ e : E, if left e = u then w e else 0) +
    (∑ v : V, ∑ e : E, if right e = v then w e else 0) = 2 * ∑ e : E, w e

end RestlessMatchings.Planning
