import Statements.InitializedBPM
import Mathlib.Order.LiminfLimsup

namespace RestlessMatchings.Planning.BPM
open Prediction Filter
noncomputable section
variable {U V E A : Type} [Fintype E] [DecidableEq E] {S : E → Type}
  {left : E → U} {right : E → V} {p : Prices S}

/-- Horizon-specific policies use the entire observed history. The supremum
is taken separately for each horizon, before passing to its upper limit. -/
def horizonOracle {Z A : Type} (q : Model Z A) (n : ℕ) (z : Z) : ℝ :=
  sSup (Set.range fun π : HistoryPolicy Z A => historyReward q π n [] z)

/-- Empty queue means normal scheduling; otherwise the first queued edge is
designated until a bad state is seen. Invalid empty-queue labels are unreachable. -/
def designatedModel (ch : Channels E S) (s : Schedule p left right) :
    Model (List E × Labels S) Unit := by
  classical
  exact {
    reward := fun (q,z) _ => match q with
      | [] => if h : p.Valid left right z then
          ∑ e ∈ s.choose ⟨z,h⟩, (ch.predictive z e).mean (ch.reward e) else 0
      | e::_ => (ch.predictive z e).mean (ch.reward e)
    next := fun (q,z) _ => match q with
      | [] => if h : p.Valid left right z then
          ((s.model ch).next ⟨z,h⟩ ()).map (fun y => ([],y.val))
        else Law.point ([],z)
      | e::es => (ch.predictive z e).map (fun x =>
          (if isBad p e x then es else e::es, clearingUpdate z e x)) }

/-- At the available history, the marginal law of the next designated
labels and clearing queue agrees with the partial-play law. Physical
slot reward includes the designated reward and any nonnegative filler
reward, and is bounded by the number of edges. The history X may contain
the controller's private random choices. -/
structure AdmissibleCompletion {X : Type} (core : Model (List E × Labels S) Unit)
    (actual : Model X Unit) (project : X → List E × Labels S) : Prop where
  next : ∀ x f, (actual.next x ()).mean (fun y => f (project y)) =
    (core.next (project x) ()).mean f
  reward : ∀ x, core.reward (project x) () ≤ actual.reward x ()
  bounded : ∀ x, actual.reward x () ≤ Fintype.card E

def RewardFactor (ch : Channels E S) (actions : A → Finset E) (p : Prices S)
    (s : Schedule p left right) (α : ℝ) : Prop :=
  ∀ (z : Labels S) (X : Type) (actual : Model X Unit) (project : X → List E × Labels S),
    AdmissibleCompletion (designatedModel ch s) actual project →
    ∀ x, (project x).1 = retainedQueue p →
      limsup (fun n : ℕ => horizonOracle (ch.model actions) n z / n) atTop / α ≤
      liminf (fun n : ℕ => blockReward actual (fun _ => ()) n x / n) atTop

/-- Reward clauses of corrected Theorem 2. The graph can be sparse. The
identity completion is partial play. Full physical assignments with every
designated conditional law preserved satisfy the same bound. -/
def CorrectedBPMReward : Prop :=
  ∀ {U V E A : Type} [Fintype U] [Fintype V] [Fintype E] [Nonempty A]
    [DecidableEq U] [DecidableEq V] [DecidableEq E] {S D : E → Type}
    [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)] [∀ e, DecidableEq (S e)] [∀ e, Fintype (D e)]
    (K : (e : E) → ThresholdData (S e) (D e)) (ch : Channels E S)
    (left : E → U) (right : E → V) (acts : A → Finset E), Represents K ch →
    (∀ a, Matching left right (acts a)) →
    let atPrices := fun pL pR (p : Prices S) (s : Schedule p left right) =>
      (∀ e, (K e).Minimizes (pL (left e)+pR (right e)) (p.w e)) ∧
      (∀ z, s.choose z = greedy left right (p.eligible z.val).toList (p.good z.val)) ∧
      AdmissibleCompletion (designatedModel ch s) (designatedModel ch s) id
    (∃ (pL : U → ℝ) (pR : V → ℝ) (p : Prices S) (s : Schedule p left right),
      (∀ u, 0 ≤ pL u) ∧ (∀ v, 0 ≤ pR v) ∧ atPrices pL pR p s ∧
      residualNorm left right p.w pL pR = 0 ∧ RewardFactor ch acts p s 3) ∧
    ∀ (pL : U → ℝ) (pR : V → ℝ), (∀ u, 0 ≤ pL u) → (∀ v, 0 ≤ pR v) →
      ∃ (p : Prices S) (s : Schedule p left right), atPrices pL pR p s ∧
      ∀ ε η : ℝ, 0 < ε → η ≤ ε/(4+ε) → residualNorm left right p.w pL pR ≤ η * ∑ e, p.w e →
        RewardFactor ch acts p s (3+ε)

end
end RestlessMatchings.Planning.BPM
