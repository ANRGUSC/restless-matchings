import Statements.RedrawLP
import Statements.MainRegret

namespace RestlessMatchings.RedrawFit
open Prediction Estimation MainRegret

/-- The general rational LP fact used when a solver is not supplied with
the fitted vectors. This is an existence prerequisite, not a running-time
axiom. Rational coefficients are interpreted over all real primal vectors. -/
def RationalLPOptima : Prop :=
  ∀ (V R : Type) [Fintype V] [Fintype R] (a : R → V → ℚ) (b : R → ℚ) (c : V → ℚ),
    let dot := fun (w : V → ℚ) (x : V → ℝ) => ∑ j, (w j:ℝ)*x j
    let ok := fun x => ∀ i, dot (a i) x ≤ (b i:ℝ)
    (∃ x, ok x) → (∃ l : ℝ, ∀ x, ok x → l ≤ dot c x) →
    ∃ x : V → ℚ, ok (fun j => (x j:ℝ)) ∧ ∀ y, ok y → dot c (fun j => (x j:ℝ)) ≤ dot c y

variable {S : Type} [Fintype S] [DecidableEq S]

def count (a j : S) (s : S) : (q : ℕ) → Steps S q → ℕ
  | 0, _ => 0
  | q+1,(y,ys) => (if s=a then (if y=j then 1 else 0) else 0) + count a j y q ys

/-- The exact rational input matrix, with the empirical point-mass fallback. -/
def empiricalMatrix (s : S) (q : ℕ) (ys : Steps S q) (a j : S) : ℚ :=
  let n := ∑ k, count a k s q ys
  if n=0 then (if a=j then 1 else 0) else count a j s q ys / (n:ℚ)

structure Fit (S : Type) [Fintype S] [DecidableEq S] (ρ p₀ : ℚ) where
  persistence : ℚ
  weights : S → ℚ
  regular : Regular ρ p₀ (persistence:ℝ) (fun j => (weights j:ℝ))

noncomputable def Fit.law {ρ p₀ : ℚ} (v : Fit S ρ p₀) (i : S) : Law S :=
  Law.ofWeights (entry (v.persistence:ℝ) (fun j => (v.weights j:ℝ)) i)
    (fun j => add_nonneg (by split <;> first | exact v.regular.1 | exact le_rfl)
      (v.regular.2.2.1 j))
    (by
      simp only [entry,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      rw [v.regular.2.2.2.1]
      ring)

/-- The fitted data are rational and the nearest-fit condition is the same
predicate appearing in the CCM regret theorem, on its actual path data. -/
def RedrawNearestFit : Prop :=
  RationalLPOptima →
  ∀ (E : Type) (S : E → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)] [∀ e, DecidableEq (S e)]
    (ρ p₀ : ℚ) (P : Kernel S) (t : E → ℝ) (w : (e : E) → S e → ℝ)
    (reg : ∀ e, Regular ρ p₀ (t e) (w e)),
    (∀ e i j, probability (P e i) (· = j) = entry (t e) (w e) i j) →
    ∀ q : ℕ, ∃ fit : Data S q → (e : E) → Fit (S e) ρ p₀,
      (∀ ω e i j, (p₀:ℝ) ≤ probability ((fit ω e).law i) (· = j)) ∧
      (∀ ω e i j, TVLe ((fit ω e).law i) ((fit ω e).law j) (ρ:ℝ)) ∧
      ∀ ω b, RowsWithin (rawRows q ω) (rowProb P) b →
        RowsWithin (rawRows q ω) (rowProb (fun e => (fit ω e).law)) b
end RestlessMatchings.RedrawFit
