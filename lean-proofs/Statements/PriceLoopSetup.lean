import Statements.RedrawRuntimeCover
import Statements.GraphPrecisionInit

namespace RestlessMatchings.CorrectedPricing
open RedrawRuntime.Binary
open Planning.BPMRuntime (repeatBlock)

/-- Remove high zero digits with one traversal of the little-endian word. -/
def canonicalWord : Word → Word × ℕ
  | [] => ([],1)
  | b::bs =>
    let (high,c) := canonicalWord bs
    (if high.isEmpty && !b then [] else b::high,c+4)

structure PriceSetup where
  grid : Word
  lipschitz : Word
  fuel : List Bool
  cost : ℕ

/-- The two lists supply the graph vertex count and a degree bound from
the represented graph. The tolerance is supplied in binary. The unary
clock consumes one cell per iteration. -/
def setupPriceLoop (vertices degree : List Bool) (tolerance : Word) : PriceSetup :=
  let (n,nc) := encodeIndex vertices.length
  let (d,dc) := encodeIndex degree.length
  let L := true::d
  let (ln,c₁) := mul L n
  let (base,c₂) := mul tolerance ln
  let (a,c₃) := mul L base
  let (b,c₄) := mul d base
  let (high,c₅) := canonicalWord a
  let (low,c₆) := canonicalWord b
  let (k,c₇) := depth high
  let (clock,c₈) := repeatBlock (true::low) (false::(degree++degree))
  ⟨powerWord k,L,false::clock,
    nc+dc+c₁+c₂+c₃+c₄+c₅+c₆+c₇+c₈+vertices.length+2*degree.length+k+10⟩

def PriceLoopSetup : Prop :=
  ∀ (vertices degree : List Bool) (tolerance : Word), let n := vertices.length
    let Δ := degree.length
    let u := value tolerance
    let L := 1+2*Δ
    0<n → 0<u →
    let a := setupPriceLoop vertices degree tolerance
    value a.grid = 2^Nat.clog 2 (2*L^2*n*u) ∧ value a.lipschitz = L ∧
      a.fuel.length = 1+L*(2*L*n*Δ*u+1).size ∧
      a.cost ≤ 300*(n+Δ+tolerance.length+3)^2

end RestlessMatchings.CorrectedPricing
