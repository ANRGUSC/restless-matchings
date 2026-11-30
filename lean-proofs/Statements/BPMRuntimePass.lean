import Statements.BPMRuntimeRound
import Statements.BinaryPriceResidual

namespace RestlessMatchings.Planning.BPMRuntime
open CorrectedPricing
open scoped BigOperators

/-- Copy little-endian binary cells into a wider lane, filling new positions
with zero. A smaller target truncates high bits. -/
def resizeWord : (W : ℕ) → {w : ℕ} → Word w → Word W × ℕ
  | 0,_,_ => (.nil,1)
  | W+1,_,.nil => (Word.zero (W+1),2*(W+1)+1)
  | W+1,_,.cons b bs =>
    let (tail,cost) := resizeWord W bs
    (.cons b tail,cost+3)

def makeResidualInput {w} (W : ℕ) (zero one grid : Word w) (a : Word w)
    (mask : List Bool) (edges : List (PricePair w)) : ResidualInputs W × ℕ :=
  let (incident,read) := incidentValues mask edges
  let (budget,sum) := sumEdgeWords zero one incident
  let (a',c₁) := resizeWord W a
  let (d',c₂) := resizeWord W grid
  let (n',c₃) := resizeWord W budget.1
  let (b',c₄) := resizeWord W budget.2
  (((a',d'),(n',b')),read+sum+c₁+c₂+c₃+c₄+4)

def gatherResidualInputs {w} (W : ℕ) (z o grid : Word w) (edges : List (PricePair w)) :
    List (Word w × List Bool) → List (ResidualInputs W) × ℕ
  | [] => ([],1)
  | (a,mask)::xs =>
    let (row,work) := makeResidualInput W z o grid a mask edges
    let (rows,rest) := gatherResidualInputs W z o grid edges xs
    (row::rows,work+rest+2)

def residualGatherBudget (e w W : ℕ) :=
  (1+e*(2*w+4)) + (1+e*(4*wordPrimitiveBudget w+3)) + 4*(3*W+1)+6

def wideResidualBudget (n W : ℕ) :=
  6+n*(10*wordPrimitiveBudget W+8)+3*wordPrimitiveBudget W

/-- Materialize the edge solver outputs once, then reuse them for both the
stopping test and the next iterate. The output vector has the same width as
the input even though the residual uses larger common denominators. -/
def sharedGraphPass {n e w W} (zero one L grid : Word w) (rz ro scale tolerance : Word W)
    (p : Vector (Word w) n) (inc : Fin n → Fin e → Bool)
    (runEdge : Fin e → PricePair w × ℕ) : Bool × Vector (Word w) n × ℕ :=
  let paid := Vector.ofFn runEdge
  let values := paid.toList.map Prod.fst
  let pass := graphPriceSweep zero one L grid (fun i => p[i]) inc (fun j => (paid[j].1,0))
  let (rs,read) := gatherResidualInputs W zero one grid values (List.ofFn fun i => (p[i],List.ofFn (inc i)))
  let (ok,test) := residualPass rz ro scale tolerance rs
  let next := Vector.ofFn fun i : Fin n => pass.1.getD i.val zero
  let copied := e*(2*w+4) + n*(1+n)*(w+n+4) + n*(e+3)+4
  (ok,next,(paid.toList.map Prod.snd).sum+pass.2+read+test+copied)

def sharedPassOverhead (n e w W : ℕ) :=
  3 + e*(2*w+3) + n*(vertexUpdateBudget w e+e*(2*w+4)+w+e+7) +
    (1+n*residualGatherBudget e w W) + wideResidualBudget n W +
    (e*(2*w+4)+n*(1+n)*(w+n+4)+n*(e+3)+4)

/-- One physical implementation of the loop's joint residual and update.
Its plus-solver bound charges each LP once. The two tests operate on the
same table and their complete reference semantics are proved together. -/
def SharedGraphPassCost : Prop :=
  ∀ (n e B : ℕ), let w := (e+4)*(B+1)+2
    let W := (n+3)*(3*w+1)+3
    ∀ (z o L grid : Word w) (rz ro scale tolerance : Word W)
      (p : Vector (Word w) n) (inc : Fin n → Fin e → Bool) (runEdge : Fin e → PricePair w × ℕ),
      z.value=0 → o.value=1 → 0<L.value → L.value ≤ 2^B →
      0<grid.value → grid.value ≤ 2^B → (∀ i : Fin n, p[i].value ≤ 2^B) →
      rz.value=0 → ro.value=1 → scale.value=2^w → 0<tolerance.value → tolerance.value ≤ 2^w →
      (∀ j, let out := (runEdge j).1
        0<out.2.value ∧ out.1.value ≤ out.2.value ∧ out.2.value ≤ 2^B) →
      let price := Vector.ofFn fun i : Fin n => (p[i].value:ℚ)/grid.value
      let budget := Vector.ofFn fun i => ∑ j, if inc i j then
        prefixValue (prefixNumbers (runEdge j).1) else 0
      let out := sharedGraphPass z o L grid rz ro scale tolerance p inc runEdge
      out.1 = decide ((∑ i : Fin n, |price[i]-budget[i]|) ≤ 1/(tolerance.value:ℚ)) ∧
      out.2.1.map (fun x => (x.value:ℚ)/grid.value) = priceRound L.value grid.value price budget ∧
      out.2.2 ≤ (∑ j, (runEdge j).2)+sharedPassOverhead n e w W

end RestlessMatchings.Planning.BPMRuntime
