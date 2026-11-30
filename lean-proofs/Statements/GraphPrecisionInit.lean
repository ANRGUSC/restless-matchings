import Statements.GraphPrecisionCost
import Statements.RedrawRuntimeBits

namespace RestlessMatchings.Planning.BPMRuntime

/-- Copy a binary zero for each cell of the block. -/
def copyZeros : List Bool → List Bool → List Bool × ℕ
  | [],tail => (tail,1)
  | _::xs,tail =>
    let (more,c) := copyZeros xs tail
    (false::more,c+2)

def repeatBlock (block : List Bool) : List Bool → List Bool × ℕ
  | [] => ([],1)
  | _::xs =>
    let (tail,c) := repeatBlock block xs
    let (out,d) := copyZeros block tail
    (out,c+d+2)

def precisionZeros (slots : List Bool) : ℕ → List Bool × ℕ
  | 0 => ([false],2)
  | k+1 =>
    let (block,c) := precisionZeros slots k
    let (out,d) := repeatBlock block slots
    (out,c+d+2)

/-- The input may be any tape long enough to cover table dimensions and source
field widths. Its contents are immaterial to choosing a safe precision. -/
def precisionInit (tape : List Bool) : List Bool × List Bool × ℕ :=
  let (block,c) := precisionZeros (false::false::false::false::tape) 9
  let (j,d) := copyZeros block [true]
  let (u,k) := copyZeros block (false::false::j)
  (j,u,c+d+k+7)

def GraphPrecisionInit : Prop :=
  ∀ (tape : List Bool), let h := tape.length
    let b := (h+4)^9
    let (j,u,cost) := precisionInit tape
    RedrawRuntime.Binary.value j = 2^b ∧
    RedrawRuntime.Binary.value u = 4*(RedrawRuntime.Binary.value j)^2 ∧
    2^uniformPriceBits h ≤ RedrawRuntime.Binary.value j ∧ cost ≤ 100*(b+1)

end RestlessMatchings.Planning.BPMRuntime
