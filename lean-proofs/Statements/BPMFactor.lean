import Statements.BPMCertificate

namespace RestlessMatchings.Planning

open scoped BigOperators
noncomputable section

def residualNorm {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
    [DecidableEq U] [DecidableEq V] (left : E → U) (right : E → V)
    (w : E → ℝ) (pL : U → ℝ) (pR : V → ℝ) : ℝ :=
  (∑ u, |pL u - vertexPrice left w u|) + ∑ v, |pR v - vertexPrice right w v|

/-- The resource-counting part of Theorem 2, including its absolute
residual. At exact balance the dual budget is 3B and every slot earns B
in reward plus drift. -/
def ResidualBudgetsStatement : Prop :=
  ∀ {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
    [DecidableEq U] [DecidableEq V] [DecidableEq E]
    (left : E → U) (right : E → V) (w credit : E → ℝ)
    (pL : U → ℝ) (pR : V → ℝ) (eligible M : Finset E),
    (∀ e, 0 ≤ w e) → MaximalMatching left right eligible M →
    (∀ e ∈ M, pL (left e) + pR (right e) + w e ≤ credit e) →
    (∀ e ∈ eligible, e ∉ M → 0 ≤ credit e) → (∀ e, e ∉ eligible → w e ≤ credit e) →
    let B := ∑ e, w e
    let ξ := residualNorm left right w pL pR
    (∑ u, pL u) + (∑ v, pR v) + B ≤ 3 * B + ξ ∧ B - ξ ≤ ∑ e, credit e

/-- The expected lower average earned by one fixed policy. -/
def selectorAverage {Z A : Type} (q : Model Z A) (π : Z → A) (z : Z) : ℝ :=
  sSup {g : ℝ | ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, n * (g - ε) ≤ blockReward q π n z}

/-- Average-reward consequence of the matching dual upper certificate and
the BPM local play-credit identities. Per-slot reward/credit identities
are against the respective actual observation kernels. -/
def CertifiedBPMFactor : Prop :=
  ∀ {U V E Z A Y D : Type} [Fintype U] [Fintype V] [Fintype E]
    [DecidableEq U] [DecidableEq V] [DecidableEq E]
    (left : E → U) (right : E → V) (w : E → ℝ) (pL : U → ℝ) (pR : V → ℝ)
    (q : Model Z A) (bpm : Model Y D) (π : Y → D)
    (eligible selected : Y → Finset E) (credit : Y → E → ℝ) (ψ : Z → ℝ) (φ : Y → ℝ)
    (lo hi cap ε η : ℝ),
    (∀ e, 0 ≤ w e) → (∀ y, MaximalMatching left right (eligible y) (selected y)) →
    (∀ y e, e ∈ selected y → pL (left e) + pR (right e) + w e ≤ credit y e) →
    (∀ y e, e ∈ eligible y → e ∉ selected y → 0 ≤ credit y e) →
    (∀ y e, e ∉ eligible y → w e ≤ credit y e) →
    (∀ z, lo ≤ ψ z) → (∀ z a, score q ψ z a ≤ (∑ u, pL u) + (∑ v, pR v) + (∑ e, w e) + ψ z) →
    (∀ y, φ y ≤ hi) → (∀ y, (∑ e, credit y e) + φ y ≤ score bpm φ y (π y)) →
    (∀ y d, bpm.reward y d ≤ cap) →
    0 ≤ ε → η ≤ ε / (4 + ε) → residualNorm left right w pL pR ≤ η * ∑ e, w e →
    ∀ z y, optimalAverage q z ≤ (3 + ε) * selectorAverage bpm π y

end
end RestlessMatchings.Planning
