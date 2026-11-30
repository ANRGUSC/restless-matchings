import Statements.BPMRuntimePass
import Statements.PriceLoopCost

namespace RestlessMatchings.Planning.BPMRuntime
open CorrectedPricing
open scoped BigOperators

/-- The solver receives the two unsigned dyadic price fields. Canonicalization
of these fields is part of the solver wrapper's charge. -/
def wordEdgeQuery {w} (grid a b : Word w) (solve : PricePair w → PricePair w × ℕ) :
    PricePair w × ℕ :=
  let (sum,addition) := a.plus b
  let (value,work) := solve (sum,grid)
  (value,work+addition+3)

def vertexPrices {n w} (grid : Word w) (p : Vector (Word w) n) : Vector ℚ n :=
  p.map fun x => (x.value:ℚ)/grid.value

def bipartiteSharedPass {u v e w W} (z o L grid : Word w) (rz ro H tol : Word W)
    (left : Fin e → Fin u) (right : Fin e → Fin v) (mask : Fin (u+v) → Fin e → Bool)
    (solve : Fin e → PricePair w → PricePair w × ℕ) (p : Vector (Word w) (u+v)) :=
  sharedGraphPass z o L grid rz ro H tol p mask (fun j =>
    wordEdgeQuery grid p[(left j).castAdd v] p[(right j).natAdd u] (solve j))

/-- A single word-level LP query returns its exact optimum in [0,1].
The contract only covers possible dyadic numerators at this grid, and
accounts for the wrapper, solver and extraction on the same call. -/
def WordSolverSpec {w e} (B cap K : ℕ) (grid : Word w)
    (solve : Fin e → PricePair w → PricePair w × ℕ) (scalar : Fin e → ℚ → ℚ) : Prop :=
  ∀ j (a : Word w), a.value ≤ 2*cap →
    let out := solve j (a,grid)
    0<out.1.2.value ∧ out.1.1.value ≤ out.1.2.value ∧ out.1.2.value ≤ 2^B ∧
    prefixValue (prefixNumbers out.1) = scalar j ((a.value:ℚ)/grid.value) ∧ out.2 ≤ K

def bipartitePassBudget (n e w W K : ℕ) :=
  e*(K+10*w+4)+sharedPassOverhead n e w W

/-- The graph implementation simulates the entire pricing loop on binary
states and returns exactly its first acceptable iterate. All iteration costs
are bounded on the reachable box, starting from the actual zero vector. -/
def BipartitePriceLoopDegree : Prop :=
  ∀ (u v e Δ t U B K : ℕ), t ≤ 2^U →
    let n := u+v
    let ℓ := 1+2*Δ
    let den := 2^(Nat.clog 2 (2*ℓ^2*n*t))
    let fuel := 1+ℓ*(2*ℓ*n*Δ*t+1).size
    let width := 2+2*ℓ.size+n.size+Δ.size+U
    let w := (e+4)*(B+1)+2
    let W := (n+3)*(3*w+1)+3
    ∀ (z o L grid : Word w) (rz ro H tol : Word W)
      (left : Fin e → Fin u) (right : Fin e → Fin v) (mask : Fin n → Fin e → Bool)
      (solve : Fin e → PricePair w → PricePair w × ℕ) (scalar : Fin e → ℚ → ℚ),
      (∀ i j, (graphIncidence left right i j:ℚ) = if mask i j then 1 else 0) →
      (∀ i, (∑ j, if mask i j then (1:ℚ) else 0) ≤ Δ) →
      z.value=0 → o.value=1 → L.value=ℓ → grid.value=den →
      rz.value=0 → ro.value=1 → H.value=2^w → tol.value=t →
      0<t → ℓ ≤ 2^B → den ≤ 2^B → Δ*den ≤ 2^B → t ≤ 2^w →
      WordSolverSpec B (Δ*den) K grid solve scalar →
      let pass := bipartiteSharedPass z o L grid rz ro H tol left right mask solve
      let out := timedPriceLoop pass fuel (Vector.replicate n z)
      out.1.map (vertexPrices grid) =
        priceRun ((graphIncidence left right).map (Int.cast : ℤ → ℚ)) scalar Δ t ∧
      out.2 ≤ (2+ℓ*width)*(bipartitePassBudget n e w W K+2)

/-- The edge count always bounds the degree. -/
def BipartitePriceLoop : Prop :=
  ∀ (u v e t U B K : ℕ), t ≤ 2^U →
    let n := u+v
    let ℓ := 1+2*e
    let den := 2^(Nat.clog 2 (2*ℓ^2*n*t))
    let fuel := 1+ℓ*(2*ℓ*n*e*t+1).size
    let width := 2+2*ℓ.size+n.size+e.size+U
    let w := (e+4)*(B+1)+2
    let W := (n+3)*(3*w+1)+3
    ∀ (z o L grid : Word w) (rz ro H tol : Word W)
      (left : Fin e → Fin u) (right : Fin e → Fin v) (mask : Fin n → Fin e → Bool)
      (solve : Fin e → PricePair w → PricePair w × ℕ) (scalar : Fin e → ℚ → ℚ),
      (∀ i j, (graphIncidence left right i j:ℚ) = if mask i j then 1 else 0) →
      z.value=0 → o.value=1 → L.value=ℓ → grid.value=den →
      rz.value=0 → ro.value=1 → H.value=2^w → tol.value=t →
      0<t → ℓ ≤ 2^B → den ≤ 2^B → e*den ≤ 2^B → t ≤ 2^w →
      WordSolverSpec B (e*den) K grid solve scalar →
      let pass := bipartiteSharedPass z o L grid rz ro H tol left right mask solve
      let out := timedPriceLoop pass fuel (Vector.replicate n z)
      out.1.map (vertexPrices grid) =
        priceRun ((graphIncidence left right).map (Int.cast : ℤ → ℚ)) scalar e t ∧
      out.2 ≤ (2+ℓ*width)*(bipartitePassBudget n e w W K+2)

end RestlessMatchings.Planning.BPMRuntime
