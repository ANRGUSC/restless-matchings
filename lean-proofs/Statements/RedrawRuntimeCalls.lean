import Statements.RedrawRuntimeExecution

namespace RestlessMatchings.RedrawRuntime
open MainRegret Prediction Estimation RedrawFit RedrawRegret Binary
open scoped BigOperators

/-- Charge supplied by a particular implementation of a called routine.
The batch counts its own traversal separately. -/
structure Charged (α : Type) where
  result : α
  cost : ℕ

/-- An eager heterogeneous cache. Each edge may have its own state type. -/
def Cache : (n : ℕ) → (Fin n → Type) → Type
  | 0, _ => Unit
  | n+1, P => P 0 × Cache n (fun i => P i.succ)

def readCache : {n : ℕ} → {P : Fin n → Type} → Cache n P → (i : Fin n) → P i
  | 0, _, _, i => Fin.elim0 i
  | _+1, _, cache, i => Fin.cases cache.1 (fun j => readCache cache.2 j) i

/-- The head and tail are computed once and retained. -/
def cacheCalls : (n : ℕ) → {P : Fin n → Type} → ((i : Fin n) → Charged (P i)) → Charged (Cache n P)
  | 0, _, _ => ⟨(),1⟩
  | n+1, _, call =>
    let first := call 0
    let others := cacheCalls n (fun i => call i.succ)
    ⟨(first.result,others.result),first.cost+others.cost+1⟩

/-- A deterministic charged fitter and planner. These are subroutine
interfaces: their implementation-specific charges are left explicit. -/
structure ChargedRoutines {m n : ℕ} (s : Edge m n → ℕ) [∀ e, NeZero (s e)] (ρ p₀ : ℚ)
    (r : (e : Edge m n) → Fin (s e) → ℝ) (hr : ∀ e, UnitTest (r e)) (c T : ℕ) where
  solve : (e : Edge m n) → (Fin (s e) → Fin (s e) → ℚ) → Charged (Fit (Fin (s e)) ρ p₀)
  optimal : ∀ e a t w, Regular ρ p₀ t (w : Fin (s e) → ℝ) →
    maxTV a ((solve e a).result.persistence:ℝ) (fun j => ((solve e a).result.weights j:ℝ)) ≤ maxTV a t w
  plan : (u : (e : Edge m n) → Fit (Fin (s e)) ρ p₀) →
    Charged (FittedSchedule (fittedChannels (fun e => (u e).law) r hr c) (p₀:ℝ) (T:ℝ)⁻¹)
  ageOne : ∀ u e, 0 < (plan u).result.price.w e → ∀ x, 0 < (plan u).result.price.factor e x 1
  greedy : ∀ u, Planning.BPM.ImplementsGreedy (plan u).result.selector

variable {m n : ℕ} {s : Edge m n → ℕ} [∀ e, NeZero (s e)] {ρ p₀ : ℚ}
  {r : (e : Edge m n) → Fin (s e) → ℝ} {hr : ∀ e, UnitTest (r e)} {c T : ℕ}

def ChargedRoutines.routines (alg : ChargedRoutines s ρ p₀ r hr c T) :
    LearnerRoutines (fun e => Fin (s e)) ρ p₀ r hr c T where
  fitAt e data := (alg.solve e data).result
  nearest := alg.optimal
  schedule u := (alg.plan u).result
  ageOne := alg.ageOne
  greedy := alg.greedy

structure BuiltSchedule (s : Edge m n → ℕ) [∀ e, NeZero (s e)] (ρ p₀ : ℚ)
    (r : (e : Edge m n) → Fin (s e) → ℝ) (hr : ∀ e, UnitTest (r e)) (c T : ℕ) where
  fits : (e : Edge m n) → Fit (Fin (s e)) ρ p₀
  policy : FittedSchedule (fittedChannels (fun e => (fits e).law) r hr c) (p₀:ℝ) (T:ℝ)⁻¹

/-- Fit each edge of the complete bipartite graph once. The planner uses
the stored output even when it reads the same fitted edge repeatedly. -/
def compileCounts (alg : ChargedRoutines s ρ p₀ r hr c T)
    (counts : (e : Edge m n) → Fin (s e) → Fin (s e) → Word) :
    Charged (BuiltSchedule s ρ p₀ r hr c T) :=
  let matrix := fun e => preparedMatrix (s e).bits (counts e)
  let table := cacheCalls m (fun i => cacheCalls n (fun j => alg.solve (i,j) (matrix (i,j))))
  let fits := fun (e : Edge m n) => readCache (readCache table.result e.1) e.2
  let planner := alg.plan fits
  ⟨⟨fits,planner.result⟩,table.cost+planner.cost+1⟩

/-- The execution's retained fits and its actual scheduler agree with the
policy in the statistical theorem. The equality counts every fitting call,
one complete planner invocation and the eager cache traversal. -/
def FittingCallComposition : Prop :=
  ∀ m n (s : Edge m n → ℕ) [∀ e,NeZero (s e)] (ρ p₀ : ℚ)
    (r : (e : Edge m n) → Fin (s e) → ℝ) (hr : ∀ e, UnitTest (r e)) (c T : ℕ)
    (alg : ChargedRoutines s ρ p₀ r hr c T)
    (counts : (e : Edge m n) → Fin (s e) → Fin (s e) → Word),
    let run := compileCounts alg counts
    let fit := fitFromCounts alg.routines counts
    run.result.fits = fit ∧ HEq run.result.policy (alg.plan fit).result ∧
    run.cost = 2+m*(n+2) + (∑ i : Fin m, ∑ j : Fin n,
      (alg.solve (i,j) (preparedMatrix (s (i,j)).bits (counts (i,j)))).cost) + (alg.plan fit).cost

end RestlessMatchings.RedrawRuntime
