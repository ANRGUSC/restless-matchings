import Statements.PlannerConstruction

namespace RestlessMatchings.Planning.BPM

open scoped BigOperators
noncomputable section

/-- Prices at both endpoint classes and minimizing local dual values can
be chosen simultaneously with exact balance, on any finite bipartite graph. -/
def BalancedPlannerStatement : Prop :=
  ∀ {U V E : Type} [Fintype U] [Fintype V] [Fintype E] [DecidableEq U] [DecidableEq V]
    {S D : E → Type} [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] [∀ e, Fintype (D e)]
    (K : (e : E) → ThresholdData (S e) (D e)) (ch : Channels E S)
    (left : E → U) (right : E → V), Represents K ch →
    ∃ (pL : U → ℝ) (pR : V → ℝ) (p : Prices S), (∀ u, 0 ≤ pL u) ∧ (∀ v, 0 ≤ pR v) ∧
      LocalRules ch p left right pL pR ∧
      (∀ e, (K e).Minimizes (pL (left e) + pR (right e)) (p.w e) ∧ ∃ i, p.v e i = 0) ∧
      residualNorm left right p.w pL pR = 0

def ImplementsGreedy {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {S : U × V → Type} {p : Prices S} (s : Schedule p Prod.fst Prod.snd) : Prop :=
  ∀ y, s.choose y = greedy Prod.fst Prod.snd (p.eligible y.val).toList (p.good y.val) ∧
    s.pad y = greedy Prod.fst Prod.snd (Finset.univ : Finset (U × V)).toList (s.choose y) ∧
    ∀ u, u ∈ (s.pad y).image Prod.fst

/-- The post-initialization exact-price guarantee with an explicit greedy
slot rule and a full assignment for rewards. The transition model updates
the retained matching's virtual labels. -/
def GreedyFactorStatement : Prop :=
  ∀ {U V A : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {S D : U × V → Type} [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] [∀ e, Fintype (D e)]
    (K : (e : U × V) → ThresholdData (S e) (D e)) (ch : Channels (U × V) S)
    (acts : A → Finset (U × V)), Fintype.card U ≤ Fintype.card V →
    Represents K ch → (∀ a, Matching Prod.fst Prod.snd (acts a)) →
    ∃ (pL : U → ℝ) (pR : V → ℝ) (p : Prices S) (s : Schedule p Prod.fst Prod.snd),
      LocalRules ch p Prod.fst Prod.snd pL pR ∧ residualNorm Prod.fst Prod.snd p.w pL pR = 0 ∧
      ImplementsGreedy s ∧ ∀ z y, optimalAverage (ch.model acts) z ≤
        3 * selectorAverage (s.model ch) (fun _ => ()) y

/-- At supplied nonnegative prices, the constructed scheduler achieves
the printed approximate factor whenever its measured residual satisfies
the author's relative normalization, also at zero total time price. -/
def GreedyApproximationStatement : Prop :=
  ∀ {U V A : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {S D : U × V → Type} [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] [∀ e, Fintype (D e)]
    (K : (e : U × V) → ThresholdData (S e) (D e)) (ch : Channels (U × V) S)
    (acts : A → Finset (U × V)) (pL : U → ℝ) (pR : V → ℝ), Fintype.card U ≤ Fintype.card V →
    Represents K ch → (∀ a, Matching Prod.fst Prod.snd (acts a)) →
    (∀ u, 0 ≤ pL u) → (∀ v, 0 ≤ pR v) →
    ∃ (p : Prices S) (s : Schedule p Prod.fst Prod.snd),
      (∀ e, (K e).Minimizes (pL e.1 + pR e.2) (p.w e) ∧ ∃ i, p.v e i = 0) ∧
      LocalRules ch p Prod.fst Prod.snd pL pR ∧ ImplementsGreedy s ∧
      ∀ ε η : ℝ, 0 ≤ ε → η ≤ ε/(4+ε) →
        residualNorm Prod.fst Prod.snd p.w pL pR ≤ η * ∑ e, p.w e →
        ∀ z y, optimalAverage (ch.model acts) z ≤
          (3+ε) * selectorAverage (s.model ch) (fun _ => ()) y

end
end RestlessMatchings.Planning.BPM
