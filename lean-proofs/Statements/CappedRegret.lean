import Statements.FinitePlanner

namespace RestlessMatchings.CappedRegret
open MainRegret Prediction Estimation
noncomputable section

/-- The finite-planner corollary for actual observations and rewards. The
fitted planner records ages at most c and uses its finite-horizon maximizing
selector. Its decisions are deployed in the original, uncapped true process. -/
def FinitePlannerRegret : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Edge m n → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] (D T q c : ℕ), (∀ e, Fintype.card (S e) ≤ D) →
    ∀ (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
      (fit : Data S q → Kernel S) (p₀ ρ δ : ℝ), 0 < p₀ → 0 ≤ ρ → ρ < 1 → 0 < δ → δ < 1 →
      (∀ e x a, p₀ ≤ probability (P e x) (· = a)) →
      (∀ e x y, TVLe (P e x) (P e y) ρ) →
      (∀ ω e x y, TVLe (fit ω e x) (fit ω e y) ρ) → ∀ hr : ∀ e, UnitTest (r e),
      (∀ ω b, RowsWithin (rawRows q ω) (rowProb P) b →
        RowsWithin (rawRows q ω) (rowProb (fit ω)) b) →
      n*(q+1) ≤ T → ρ^c ≤ 1/(T : ℝ) →
      let X := Real.log (4 * (Fintype.card (Edge m n) : ℝ) * D / δ)
      32 * p₀⁻¹ * X ≤ q →
      let Λ := (1-ρ)⁻¹
      let B := (Fintype.card (Edge m n) : ℝ) * Λ
      let β := 12 * Real.sqrt ((D+X)/(p₀*q))
      let edges := (design prior r).selected
      let p := Span.process (FinitePlanner.model P prior r hr id) edges
      let f := fun ω => Span.process (FinitePlanner.model (fit ω) prior r hr (fun y => min y c)) edges
      ∀ (v : Horizon.Optimum p) (vq : (ω : Data S q) → Horizon.Optimum (f ω)),
        v.value T (fun _ => .unseen 0) -
          (explorationLaw hmn q P prior).mean (fun ω => explorationReward r q ω +
            Horizon.rollout p (vq ω).select (T-n*(q+1)) (afterCover hmn q ω)) ≤
        (m:ℝ)*n*(q+1) + 2*m*(Λ+Λ^2)*T*β + 2*B + δ*m*T + 2*m*(1+Λ)

/-- The entire coordinate stored by the finite planner. -/
abbrev Stored (S : Type) (c : ℕ) := Option S × Fin (c+1)

def storeAge (c y : ℕ) : Fin (c+1) := ⟨min y c, Nat.lt_succ_of_le (min_le_right _ _)⟩

def store {S : Type} (c : ℕ) : Label S → Stored S c
  | .unseen y => (none, storeAge c y)
  | .seen s y => (some s, storeAge c y)

def storedModel {E : Type} {S : E → Type} (P : Kernel S)
    (prior : (e : E) → Law (S e)) (r : (e : E) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (c : ℕ) :
    Span.Model E S (fun e => Stored (S e) c) where
  law e z := match z.1 with
    | none => predict (P e) (prior e) z.2
    | some s => predict (P e) (Law.point s) z.2
  age _ z := (z.1,storeAge c ((z.2 : ℕ)+1))
  record _ x := (some x,storeAge c 1)
  utility := r
  bounded := hr

def maximizingAction {A : Type} [Fintype A] [Nonempty A] (score : A → ℝ) : A :=
  Classical.choose (Finset.exists_max_image Finset.univ score Finset.univ_nonempty)

/-- A finite table of backward-induction scores indexed only by the stored ages. -/
def finiteAction {E A : Type} [DecidableEq E] [Fintype A] [Nonempty A] {S : E → Type}
    (m : Span.Model E S (fun e => Stored (S e) c)) (edges : A → List E)
    (n : ℕ) (z : (e : E) → Stored (S e) c) : A :=
  maximizingAction fun a => Horizon.backup (Span.process m edges) (Span.value m edges 1 n) z a

/-- Backward induction over a finite state space supplies an actual maximizing
policy in the fitted process. Its decisions depend only on the capped labels. -/
def FiniteBackwardInduction : Prop :=
  ∀ (E A : Type) [Fintype E] [DecidableEq E] [Fintype A] [Nonempty A]
    (S : E → Type) [∀ e, Fintype (S e)] (Q : Kernel S) (prior : (e : E) → Law (S e))
    (r : (e : E) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (c : ℕ) (edges : A → List E),
    let full := FinitePlanner.model Q prior r hr (fun t => min t c)
    let finite := storedModel Q prior r hr c
    Finite ((e : E) → Stored (S e) c) ∧
    ∃ v : Horizon.Optimum (Span.process full edges), ∀ n z,
      v.select n z = finiteAction finite edges n (fun e => store c (z e)) ∧
      v.value n z = Span.value finite edges 1 n (fun e => store c (z e))

def FinitePlannerCorollary : Prop := FinitePlannerRegret ∧ FiniteBackwardInduction

end
end RestlessMatchings.CappedRegret
