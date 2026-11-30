import Statements.CCM
import Statements.UniformEstimation
import Statements.Regret
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace RestlessMatchings.MainRegret
open Prediction Planning Estimation BiasPerturbation
noncomputable section

abbrev Edge (m n : ℕ) := Fin m × Fin n
abbrev Assignment (m n : ℕ) := Fin m ↪ Fin n
abbrev Kernel {E : Type} (S : E → Type) := (e : E) → S e → Law (S e)

inductive Label (S : Type) where
  | unseen (age : ℕ)
  | seen (s : S) (age : ℕ)

def design {m n : ℕ} {S : Edge m n → Type}
    (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ) :
    InformationDesign (Edge m n) (Assignment m n) S (fun e => Label (S e)) where
  selected a := (List.finRange m).map fun i => (i, a i)
  start z e := match z e with
    | .unseen _ => prior e
    | .seen x _ => Law.point x
  age z e := match z e with
    | .unseen t | .seen _ t => t
  reward := r
  ageBase z e := match z e with
    | .unseen t => .unseen (t+1)
    | .seen x t => .seen x (t+1)
  record _ x := .seen x 1

abbrev Block {E : Type} (S : E → Type) (q : ℕ) (e : E) := S e × Steps (S e) q
abbrev Data {E : Type} (S : E → Type) (q : ℕ) := (e : E) → Block S q e

def finalState {S : Type} (s : S) : (q : ℕ) → Steps S q → S
  | 0, _ => s
  | q+1, (y,ys) => finalState y q ys

def paid {S : Type} (r : S → ℝ) (s : S) : (q : ℕ) → Steps S q → ℝ
  | 0, _ => r s
  | q+1, (y,ys) => r s + paid r y q ys

def coverIndex {m n : ℕ} [NeZero n] (hmn : m ≤ n) (e : Edge m n) : Fin n :=
  e.2 - e.1.castLE hmn

def startLaw {m n : ℕ} [NeZero n] {S : Edge m n → Type} (hmn : m ≤ n) (q : ℕ)
    (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (e : Edge m n) : Law (S e) :=
  predict (P e) (prior e) ((coverIndex hmn e).val*(q+1))

def blockLaw {m n : ℕ} [NeZero n] {S : Edge m n → Type} (hmn : m ≤ n) (q : ℕ)
    (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (e : Edge m n) : Law (Block S q e) :=
  (startLaw hmn q P prior e).bind fun x => (paths (P e) x q).map fun ys => (x,ys)

/-- Independent product sampled in list order into a dependent coordinate vector. -/
def independent {E : Type} [DecidableEq E] {B : E → Type}
    (rows : (e : E) → Law (B e)) (base : (e : E) → B e) : List E → Law ((e : E) → B e)
  | [] => Law.point base
  | e :: es => (independent rows base es).bind fun z =>
    (rows e).map fun x => Function.update z e x

def initialTrace {S : Type} (x : S) : (q : ℕ) → Steps S q
  | 0 => ()
  | q+1 => (x,initialTrace x q)

/-- The cover's joint observation law, including the unobserved transitions
before each edge's observation block. Every edge is sampled in exactly one block. -/
def explorationLaw {m n : ℕ} [NeZero n] {S : Edge m n → Type} [∀ e, Nonempty (S e)]
    (hmn : m ≤ n) (q : ℕ) (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) : Law (Data S q) :=
  independent (blockLaw hmn q P prior) (fun e =>
    let x : S e := Classical.choice inferInstance
    (x,initialTrace x q)) Finset.univ.toList

def explorationReward {m n : ℕ} {S : Edge m n → Type}
    (r : (e : Edge m n) → S e → ℝ) (q : ℕ) (x : Data S q) : ℝ :=
  ∑ e, paid (r e) (x e).1 q (x e).2

def afterCover {m n : ℕ} [NeZero n] {S : Edge m n → Type}
    (hmn : m ≤ n) (q : ℕ) (x : Data S q) (e : Edge m n) : Label (S e) :=
  .seen (finalState (x e).1 q (x e).2) ((n-1-(coverIndex hmn e).val)*(q+1)+1)

def rowProb {E : Type} {S : E → Type} [∀ e, DecidableEq (S e)] (P : Kernel S) : RowValues S :=
  fun e a F => probability (P e a) (· ∈ F)

def rawRows {E : Type} {S : E → Type} [∀ e, DecidableEq (S e)]
    (q : ℕ) (obs : Data S q) : RowValues S :=
  fun e a F => empirical a (· ∈ F) (obs e).1 q (obs e).2

/-- Finite-horizon strong regret on K(m,n) with the exact CCM distribution,
nearest feasible row projection, and fitted policy. The ACOE selector and
the span bounds are the prerequisite from Lemma 'Observation-indexed bias span'. -/
def StrongRegret : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Edge m n → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] (D T q : ℕ), (∀ e, Fintype.card (S e) ≤ D) →
    ∀ (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
      (fit : Data S q → Kernel S) (p₀ ρ δ : ℝ), 0 < p₀ → 0 ≤ ρ → ρ < 1 → 0 < δ → δ < 1 →
      (∀ e x a, p₀ ≤ probability (P e x) (· = a)) →
      (∀ ω e x y, TVLe (fit ω e x) (fit ω e y) ρ) → (∀ e, UnitTest (r e)) →
      (∀ ω b, RowsWithin (rawRows q ω) (rowProb P) b →
        RowsWithin (rawRows q ω) (rowProb (fit ω)) b) →
      n*(q+1) ≤ T →
      let X := Real.log (4 * (Fintype.card (Edge m n) : ℝ) * D / δ)
      32 * p₀⁻¹ * X ≤ q →
      let Λ := (1-ρ)⁻¹
      let B := (Fintype.card (Edge m n) : ℝ) * Λ
      let β := 12 * Real.sqrt ((D+X)/(p₀*q))
      let p := informationModel (design prior r) P
      let f := fun ω => informationModel (design prior r) (fit ω)
      ∀ (sp : Solution p) (sq : (ω : Data S q) → Solution (f ω))
        (v : Horizon.Optimum (CCM.horizonModel p)),
        LabelOscillation sp.bias Λ → SpanAtMost sp.bias B →
        (∀ ω, LabelOscillation (sq ω).bias Λ) → (∀ ω, SpanAtMost (sq ω).bias B) →
        v.value T (fun _ => .unseen 0) -
          (explorationLaw hmn q P prior).mean (fun ω => explorationReward r q ω +
            blockReward p (sq ω).select (T-n*(q+1)) (afterCover hmn q ω)) ≤
        m*n*(q+1:ℕ) + 2*(m:ℝ)*(Λ+Λ^2)*T*β + 2*B + δ*m*T

/-- The integer balancing the linear exploration cost a q and exploitation
cost b T / √q, with a lower cutoff imposed by row estimation. -/
def explorationChoice (a b : ℝ) (T qmin : ℕ) : ℕ :=
  max qmin ⌈((b*T/a)^(1/3 : ℝ))^2⌉₊

def ExplorationOptimization : Prop :=
  ∀ (a b : ℝ) (T qmin : ℕ), 0 < a → 0 < b → 0 < T →
    let q := explorationChoice a b T qmin
    qmin ≤ q ∧ 0 < q ∧
    a*(q+1) + b*T/Real.sqrt q ≤
      2*(a*b^2)^(1/3 : ℝ)*(T : ℝ)^(2/3 : ℝ) + a*(qmin+2)

/-- Optimized CCM on a feasible horizon: choose δ=1/T and round the
continuous exploration optimum upward, subject to the estimation cutoff. -/
def OptimizedStrongRegret : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Edge m n → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] (D T : ℕ), (∀ e, Fintype.card (S e) ≤ D) → 1 < T →
    ∀ (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
      (p₀ ρ : ℝ), 0 < p₀ → 0 ≤ ρ → ρ < 1 → (∀ e, UnitTest (r e)) →
      (∀ e x a, p₀ ≤ probability (P e x) (· = a)) →
      let Λ := (1-ρ)⁻¹
      let B := (Fintype.card (Edge m n) : ℝ) * Λ
      let δ := (T : ℝ)⁻¹
      let X := Real.log (4*(Fintype.card (Edge m n) : ℝ)*D/δ)
      let a := (m : ℝ)*n
      let b := 24*m*(Λ+Λ^2)*Real.sqrt ((D+X)/p₀)
      let qmin := ⌈32*p₀⁻¹*X⌉₊
      let q := explorationChoice a b T qmin
      n*(q+1) ≤ T →
      ∀ fit : Data S q → Kernel S,
      (∀ ω e x y, TVLe (fit ω e x) (fit ω e y) ρ) →
      (∀ ω d, RowsWithin (rawRows q ω) (rowProb P) d →
        RowsWithin (rawRows q ω) (rowProb (fit ω)) d) →
      let p := informationModel (design prior r) P
      let f := fun ω => informationModel (design prior r) (fit ω)
      ∀ (sp : Solution p) (sq : (ω : Data S q) → Solution (f ω))
        (v : Horizon.Optimum (CCM.horizonModel p)),
        LabelOscillation sp.bias Λ → SpanAtMost sp.bias B →
        (∀ ω, LabelOscillation (sq ω).bias Λ) → (∀ ω, SpanAtMost (sq ω).bias B) →
        v.value T (fun _ => .unseen 0) -
          (explorationLaw hmn q P prior).mean (fun ω => explorationReward r q ω +
            blockReward p (sq ω).select (T-n*(q+1)) (afterCover hmn q ω)) ≤
        2*(a*b^2)^(1/3 : ℝ)*(T : ℝ)^(2/3 : ℝ)+a*(qmin+2)+2*B+m

/-- Both the fixed-budget and optimized-budget conclusions of the strong
regret theorem, conditional on the preceding ACOE and span lemma. -/
def StrongRegretBounds : Prop := StrongRegret ∧ OptimizedStrongRegret

end
end RestlessMatchings.MainRegret
