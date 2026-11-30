import Statements.BPMFactor

namespace RestlessMatchings.Planning.BPM

open RestlessMatchings.Prediction RestlessMatchings.BiasPerturbation
open scoped BigOperators
noncomputable section

abbrev Labels {E : Type} (S : E → Type) := (e : E) → S e × ℕ

/-- The natural number stores idle slots since the preceding observation.
Zero means the current predictive distribution is the age-one row. -/
def age {E : Type} {S : E → Type} (z : Labels S) (e : E) : ℕ := (z e).2 + 1

def aged {E : Type} {S : E → Type} (z : Labels S) : Labels S :=
  fun e => ((z e).1, (z e).2 + 1)

def after {E : Type} [DecidableEq E] {S : E → Type} (z : Labels S) (M : Finset E) :
    Observations S M.toList → Labels S :=
  nextLabel (aged z) (fun _ x => (x,0)) M.toList

structure Channels (E : Type) (S : E → Type) where
  reward : (e : E) → S e → ℝ
  bounded : ∀ e, UnitTest (reward e)
  row : (e : E) → S e → ℕ → Law (S e)

def Channels.predictive {E : Type} {S : E → Type} (ch : Channels E S) (z : Labels S) :
    (e : E) → Law (S e) := fun e => ch.row e (z e).1 (age z e)

def Channels.model {E A : Type} [DecidableEq E] {S : E → Type}
    (ch : Channels E S) (actions : A → Finset E) : Model (Labels S) A where
  reward z a := ∑ e ∈ actions a, (ch.predictive z e).mean (ch.reward e)
  next z a := (productLaw (ch.predictive z) (actions a).toList).map (after z (actions a))

def globalPotential {E : Type} [Fintype E] {S : E → Type}
    (φ : (e : E) → S e × ℕ → ℝ) (z : Labels S) : ℝ := ∑ e, φ e (z e)

def upperLocal {E : Type} {S : E → Type} (ch : Channels E S) (w : E → ℝ)
    (v : (e : E) → S e → ℝ) (e : E) (x : S e × ℕ) : ℝ :=
  v e x.1 + w e * (x.2 + 1 : ℕ) - ch.reward e x.1

/-- Bellman upper certificate for every feasible matching and every actual
age label, derived from the local dual rows. -/
def MatchingDualStatement : Prop :=
  ∀ {U V E A : Type} [Fintype U] [Fintype V] [Fintype E]
    [DecidableEq U] [DecidableEq V] [DecidableEq E] {S : E → Type}
    (ch : Channels E S) (actions : A → Finset E) (left : E → U) (right : E → V)
    (w : E → ℝ) (pL : U → ℝ) (pR : V → ℝ) (v : (e : E) → S e → ℝ),
    (∀ e, 0 ≤ w e) → (∀ u, 0 ≤ pL u) → (∀ x, 0 ≤ pR x) →
    (∀ e k, 0 ≤ v e k) → (∀ a, Matching left right (actions a)) →
    (∀ e k d, 1 ≤ d → ch.reward e k + (ch.row e k d).mean (v e) - v e k ≤
      pL (left e) + pR (right e) + d * w e) →
    let ψ := globalPotential (upperLocal ch w v)
    (∀ z, -(Fintype.card E : ℝ) ≤ ψ z) ∧
    ∀ z a, score (ch.model actions) ψ z a ≤ (∑ u, pL u) + (∑ x, pR x) + (∑ e, w e) + ψ z

end
end RestlessMatchings.Planning.BPM
