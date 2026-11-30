import Statements.BPMRuntimeGraphPrice
import Statements.BPMRuntimeDesignation

namespace RestlessMatchings.Planning.BPMRuntime
open BPM Matrix
open scoped BigOperators

/-- Ordinary unsigned incidence of a bipartite graph. The real input
consists only of the two endpoint indices for each edge. -/
def graphIncidence {u v e : ℕ} (left : Fin e → Fin u) (right : Fin e → Fin v) :
    Matrix (Fin (u+v)) (Fin e) ℤ := fun i j =>
  Fin.addCases (fun x => if left j=x then 1 else 0) (fun y => if right j=y then 1 else 0) i

def vertexAt {n : ℕ} (prices : Option (Vector (Option ℚ) n)) (i : Fin n) : ℚ :=
  ((prices.bind fun p => p[i]).getD 0)

/-- Use the computed vertex prices for a final LP call per edge; the
nonnegative clipping totalizes the local solver's input type. -/
def finalEdge {e : ℕ} {s d : Fin e → ℕ}
    {K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j))}
    (data : ∀ j, RationalEndpoints (K j))
    (solve : ∀ j c, 0 ≤ c → PriceAnswer (data j).model c) (j : Fin e) (cost : ℚ) :
    PriceAnswer (data j).model (max cost 0) :=
  solve j _ (le_max_right _ _)

/-- Starting with an arbitrary finite bipartite input graph and a local
primal-dual solver, the source pricing algorithm obtains the endpoint
prices and final LP values that balance the graph exactly. -/
def ExactBipartitePrices : Prop :=
  ∀ (u v e : ℕ) (s d : Fin e → ℕ)
    (K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j))) (ch : Channels (Fin e) (fun j => Fin (s j+1)))
    (data : ∀ j, RationalEndpoints (K j)) (left : Fin e → Fin u) (right : Fin e → Fin v)
    (solve : ∀ j c, 0 ≤ c → PriceAnswer (data j).model c), Represents K ch →
    let result := graphExactPriceVector (graphIncidence left right) (fun j => (data j).model) solve
    let lp := fun x : Fin u => vertexAt result (x.castAdd v)
    let rp := fun y : Fin v => vertexAt result (y.natAdd u)
    let solution := fun j => finalEdge data solve j (lp (left j)+rp (right j))
    result = some (Vector.ofFn fun i => some (vertexAt result i)) ∧
    (∀ x, 0 ≤ lp x) ∧ (∀ y, 0 ≤ rp y) ∧
    residualNorm left right (fun j => ((solution j).x none:ℝ))
      (fun x => (lp x:ℝ)) (fun y => (rp y:ℝ)) = 0

end RestlessMatchings.Planning.BPMRuntime
