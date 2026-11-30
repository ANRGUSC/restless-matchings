import Statements.BinaryPriceUpdate
import Statements.RationalPriceRun

namespace RestlessMatchings.Planning.BPMRuntime
open CorrectedPricing
open scoped BigOperators

/-- Store each local LP value once; providing the same value to both
endpoints subsequently incurs no further solver calls. -/
def cacheEdgeValues {w : ℕ} : List (PricePair w × ℕ) → List (PricePair w) × ℕ
  | [] => ([],1)
  | (value,charge)::xs =>
    let (rest,cost) := cacheEdgeValues xs
    (value::rest,charge+cost+2*w+3)

/-- Sequentially copy the incident entries of the edge-value table. -/
def incidentValues {w : ℕ} : List Bool → List (PricePair w) → List (PricePair w) × ℕ
  | flag::flags,v::vs =>
    let (more,rest) := incidentValues flags vs
    if flag then (v::more,rest+2*w+4) else (more,rest+2)
  | _,_ => ([],1)

def updateVertices {w : ℕ} (zero one L grid : Word w) (edges : List (PricePair w)) :
    List (Word w × List Bool) → List (Word w) × ℕ
  | [] => ([],1)
  | (a,mask)::xs =>
    let (incident,reads) := incidentValues mask edges
    let (next,math) := updatePriceWord zero one L grid a incident
    let (more,rest) := updateVertices zero one L grid edges xs
    (next::more,reads+math+rest+w+3)

def graphPriceSweep {n e w : ℕ} (zero one L grid : Word w) (p : Fin n → Word w)
    (inc : Fin n → Fin e → Bool) (runEdge : Fin e → PricePair w × ℕ) : List (Word w) × ℕ :=
  let (edges,solver) := cacheEdgeValues (List.ofFn runEdge)
  let (next,updates) := updateVertices zero one L grid edges (List.ofFn fun i => (p i,List.ofFn (inc i)))
  (next,solver+updates+n*(e+3)+1)

def vertexUpdateBudget (w e : ℕ) :=
  let primitive := 2*w+1+w*(20*w+4)+(13*w+2)
  6+e*(4*primitive+3)+6*primitive+(2*w+2+w*(23*w+7))

/-- One complete graph update computes every rational reference coordinate
and charges each edge LP once, followed by polynomial binary arithmetic
and dense-table scans. B bounds the stored prices, grid and LP output sizes. -/
def GraphSweepCost : Prop :=
  ∀ (n e B : ℕ), let w := (e+4)*(B+1)+2
    ∀ (zero one L grid : Word w) (p : Fin n → Word w) (inc : Fin n → Fin e → Bool)
      (runEdge : Fin e → PricePair w × ℕ),
      zero.value=0 → one.value=1 → 0<L.value → L.value ≤ 2^B →
      0<grid.value → grid.value ≤ 2^B → (∀ i, (p i).value ≤ 2^B) →
      (∀ j, let out := (runEdge j).1
        0 < out.2.value ∧ out.1.value ≤ out.2.value ∧ out.2.value ≤ 2^B) →
      let initial := Vector.ofFn fun i => ((p i).value : ℚ)/grid.value
      let budget := Vector.ofFn fun i => ∑ j, if inc i j then
        prefixValue (prefixNumbers (runEdge j).1) else 0
      let result := graphPriceSweep zero one L grid p inc runEdge
      result.1.map (fun x => (x.value : ℚ)/grid.value) =
        (priceRound L.value grid.value initial budget).toList ∧
      result.2 ≤ (∑ j, (runEdge j).2) + 3 + e*(2*w+3) +
        n*(vertexUpdateBudget w e+e*(2*w+4)+w+e+7)

end RestlessMatchings.Planning.BPMRuntime
