import SolverAudit.Statements.EngineGraphLoop
import Statements.Implementation.PhysicalExactGraph

namespace RestlessMatchings.NativeSolver.Binary
open Polynomial Planning Planning.BPMRuntime CorrectedPricing BPM
open scoped BigOperators

def exactLayout {s d : ℕ} {K : ThresholdData (Fin (s+1)) (Fin d)} (data : RationalEndpoints K)
    (unit : ∀ i, data.model.reward i ≤ 1) : PriceLayout s d where
  model := data.model
  rows := (finProdFinEquiv.optionCongr.trans (finSuccEquiv ((s+1)*d)).symm).trans
    (finCongr (by simp [rowCount,Fintype.card_prod]))
  cols := (finSuccEquiv (s+1)).symm.trans (finCongr (by simp [colCount]))
  age := data.age ▸ K.age_pos
  reward := unit

def exactMask {u v e} (left : Fin e → Fin u) (right : Fin e → Fin v) (i : Fin (u+v)) (j : Fin e) :=
  decide (graphIncidence left right i j = 1)

/-- The source supplies the local endpoint tables. A single encoding-size
bound covers the graph and all fields. This computation pays for writing
its precision, setting up the iteration, solving the graph, and decoding
the actual stopped binary vector. -/
noncomputable def exactBinaryTable {u v e} {s d : Fin e → ℕ}
    (g : Engine) (calls : g.Calls) (tape : List Bool)
    (left : Fin e → Fin u) (right : Fin e → Fin v) (a : ∀ j, PriceLayout (s j) (d j)) :=
  let h := tape.length
  let n := u+v
  let P := (h+4)^9
  let init := precisionInit tape
  let J := RedrawRuntime.Binary.value init.1
  let setup := setupPriceLoop (List.replicate n false) (List.replicate e false) init.2.1
  let w := engineLane g exactPrecisionPolynomial h e
  let grid := (loadLane w setup.grid).1
  if n=0 then ([],init.2.2+1) else
    let run := engineGraphRunSetup g calls exactPrecisionPolynomial h setup init.2.1 left right (exactMask left right) a
    let decoded := stoppedTable P J grid run.1
    (decoded.1,init.2.2+setup.cost+run.2+decoded.2+laneSizeTicks (engineEnvelope g exactPrecisionPolynomial).outputWidth h e n+1)

end RestlessMatchings.NativeSolver.Binary
