import Statements.ClearedReward
import Statements.GreedyFactor

namespace RestlessMatchings.Planning.BPM
open RestlessMatchings.Prediction
open scoped BigOperators
noncomputable section

def retainedQueue {E : Type} [Fintype E] [DecidableEq E] {S : E → Type} (p : Prices S) : List E :=
  (Finset.univ.filter (fun e => 0 < p.w e)).toList

/-- Once the initialization queue is empty the labels are valid. The
fallback only totalizes the function at unused inputs. -/
def runAfter {U V E : Type} [Fintype E] [DecidableEq E] {S : E → Type} {p : Prices S}
    {left : E → U} {right : E → V} (s : Schedule p left right) (ch : Channels E S)
    (n : ℕ) (z : Labels S) : ℝ := by
  classical
  exact if h : p.Valid left right z then blockReward (s.model ch) (fun _ => ()) n ⟨z,h⟩ else 0

def clearingPay {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {S : U × V → Type} (ch : Channels (U × V) S) (z : Labels S) (e : U × V) : ℝ :=
  ∑ j ∈ greedy Prod.fst Prod.snd (Finset.univ : Finset (U × V)).toList {e},
    (ch.predictive z j).mean (ch.reward j)

/-- From every arbitrary initial label, the price-derived and greedily
padded policy has an additive constant independent of the horizon in its
factor guarantee. Dividing by the horizon gives the average-reward result.
Under the virtual-label semantics padding earns a reward and updates no
retained history unless the edge also belongs to the retained matching. -/
def InitializedBPMStatement : Prop :=
  ∀ {U V A : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {S D : U × V → Type} [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] [∀ e, Fintype (D e)]
    (K : (e : U × V) → ThresholdData (S e) (D e)) (ch : Channels (U × V) S)
    (acts : A → Finset (U × V)) (pL : U → ℝ) (pR : V → ℝ), Fintype.card U ≤ Fintype.card V →
    Represents K ch → (∀ a, Matching Prod.fst Prod.snd (acts a)) →
    (∀ u, 0 ≤ pL u) → (∀ v, 0 ≤ pR v) →
    ∃ (p : Prices S) (s : Schedule p Prod.fst Prod.snd), ImplementsGreedy s ∧
      (∀ e, (K e).Minimizes (pL e.1+pR e.2) (p.w e)) ∧
      ∀ ε η : ℝ, 0 ≤ ε → η ≤ ε/(4+ε) → residualNorm Prod.fst Prod.snd p.w pL pR ≤ η * ∑ e, p.w e →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n z z₀, n*optimalAverage (ch.model acts) z ≤
        (3+ε) * queueEarned ch p (clearingPay ch) (runAfter s ch) n (retainedQueue p) z₀ + C

/-- Exact balanced prices and the corresponding factor-three whole-run
guarantee exist for every represented finite-breakpoint channel. -/
def InitializedExactBPMStatement : Prop :=
  ∀ {U V A : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {S D : U × V → Type} [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] [∀ e, Fintype (D e)]
    (K : (e : U × V) → ThresholdData (S e) (D e)) (ch : Channels (U × V) S)
    (acts : A → Finset (U × V)), Fintype.card U ≤ Fintype.card V → Represents K ch →
    (∀ a, Matching Prod.fst Prod.snd (acts a)) →
    ∃ (pL : U → ℝ) (pR : V → ℝ) (p : Prices S) (s : Schedule p Prod.fst Prod.snd),
      (∀ e, (K e).Minimizes (pL e.1+pR e.2) (p.w e)) ∧
      residualNorm Prod.fst Prod.snd p.w pL pR = 0 ∧ ImplementsGreedy s ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n z z₀, n*optimalAverage (ch.model acts) z ≤
        3 * queueEarned ch p (clearingPay ch) (runAfter s ch) n (retainedQueue p) z₀ + C

end
end RestlessMatchings.Planning.BPM
