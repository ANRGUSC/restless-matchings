import Statements.BPMRuntimeExactPlan
import Statements.BPMRuntimePriceSweep

namespace RestlessMatchings.Planning.BPMRuntime
open CorrectedPricing
open scoped BigOperators

/-- Compute the actual activation price from its two stored dyadic
numerators, then execute one local solver call and retain its output. -/
def queryEdgeWords {w : ℕ} (grid a b : Word w) (solve : ℚ → PricePair w × ℕ) : PricePair w × ℕ :=
  let (total,priceWork) := a.plus b
  let (out,lpWork) := solve ((total.value:ℚ)/grid.value)
  (out,priceWork+lpWork+3)

def bipartitePriceSweep {u v e w : ℕ} (z one L grid : Word w) (p : Fin (u+v) → Word w)
    (left : Fin e → Fin u) (right : Fin e → Fin v) (mask : Fin (u+v) → Fin e → Bool)
    (solve : Fin e → ℚ → PricePair w × ℕ) : List (Word w) × ℕ :=
  graphPriceSweep z one L grid p mask (fun j =>
    queryEdgeWords grid (p ((left j).castAdd v)) (p ((right j).natAdd u)) (solve j))

/-- The actual graph-level bit computation faithfully refines one reference
price iteration, including the endpoint sums that become local LP queries.
Separate solver charges are incurred once for each queried edge. The
graph's fixed binary incidence mask is available to all iterations. -/
def BipartitePriceSweep : Prop :=
  ∀ (u v e B : ℕ), let w := (e+4)*(B+1)+2
    ∀ (z one L grid : Word w) (p : Fin (u+v) → Word w) (left : Fin e → Fin u)
      (right : Fin e → Fin v) (mask : Fin (u+v) → Fin e → Bool)
      (solve : Fin e → ℚ → PricePair w × ℕ) (scalar : Fin e → ℚ → ℚ),
      (∀ i j, (graphIncidence left right i j:ℚ) = if mask i j then 1 else 0) →
      z.value=0 → one.value=1 → 0<L.value → L.value ≤ 2^B →
      0<grid.value → grid.value ≤ 2^B → (∀ i, (p i).value ≤ 2^B) →
      (∀ j, let c := ((p ((left j).castAdd v)).value:ℚ)/grid.value +
          ((p ((right j).natAdd u)).value:ℚ)/grid.value
        let out := (solve j c).1
        0<out.2.value ∧ out.1.value ≤ out.2.value ∧ out.2.value ≤ 2^B ∧
        prefixValue (prefixNumbers out) = scalar j c) →
      let price := Vector.ofFn fun i => ((p i).value:ℚ)/grid.value
      let M := (graphIncidence left right).map (Int.cast : ℤ → ℚ)
      let ref := priceRound L.value grid.value price (priceBudgets M scalar price)
      let query := fun j => price[(left j).castAdd v] + price[(right j).natAdd u]
      let out := bipartitePriceSweep z one L grid p left right mask solve
      out.1.map (fun x => (x.value:ℚ)/grid.value) = ref.toList ∧
      out.2 ≤ (∑ j, (solve j (query j)).2) + 3 + e*(12*w+7) +
        (u+v)*(vertexUpdateBudget w e+e*(2*w+4)+w+e+7)

end RestlessMatchings.Planning.BPMRuntime
