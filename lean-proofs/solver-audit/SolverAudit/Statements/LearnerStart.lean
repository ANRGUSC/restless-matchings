import SolverAudit.Statements.InitialLabels
import SolverAudit.Statements.LearnerQueue
import SolverAudit.Statements.LearnerReplay
import SolverAudit.Statements.LearnerRuntime

namespace RestlessMatchings.NativeSolver
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Planning BPM BPMRuntime Polynomial
open OAI.ExactQuantumFactoring.BitStackProgram

noncomputable def deploymentHeight (g : Binary.Engine) (x : ℕ) :=
  (Binary.finalQuerySize g X).eval ((learnerLayoutPolynomial g.B g.E).eval x)

noncomputable def deploymentWidth (g : Binary.Engine) (x : ℕ) :=
  let H := deploymentHeight g x
  let E := Binary.engineEnvelope g X
  Binary.PriceLayout.finalWidth H (E.queryWidth.eval H) (E.outputWidth.eval H)

def edgeKey {m n} (e : MainRegret.Edge m n) : MatchingCost.Edge := (e.1.val.bits,e.2.val.bits)

noncomputable def queueStartPolynomial (g : Binary.Engine) : Polynomial ℕ :=
  200*(finalSizePolynomial g+1)^2*(slotWidthPolynomial g+1)

variable {m n D T : ℕ} {g : Binary.Engine} {calls : g.Calls} {s : MainRegret.Edge m n → ℕ} {ρ p₀ : ℚ}
  {fit : ∀ e, Fit (Fin (s e+1)) ρ p₀} {r : ∀ e, Fin (s e+1) → ℚ}
  {hr : ∀ e, UnitTest (fun i => (r e i:ℝ))}
  {plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e))}

noncomputable def labelBootTicks (x : ℕ) (g : Binary.Engine)
    (hist : Data (fun e => Fin (s e+1)) (executableCover n T).1) :=
  let W := deploymentWidth g x
  let cv := (RedrawRuntime.Binary.coverWords n.bits T.bits).1
  1+∑ e : MainRegret.Edge m n,
    (Binary.InitialLabels.ticks (Binary.InitialLabels.source W cv hist e)+(edgeKey e).1.length+(edgeKey e).2.length+5)

noncomputable def queueBootTicks (x : ℕ) (i : DeploymentAt g calls s fit r hr plan x) :=
  (installedQueueStart (installedQueueTables ((queueOrder m n).map edgeKey) (i.tables (deploymentHeight g x)).1)).2

def StartMemory [NeZero n] (hmn : m ≤ n) (x : ℕ)
    (hist : Data (fun e => Fin (s e+1)) (executableCover n T).1) (i : DeploymentAt g calls s fit r hr plan x) : Prop :=
  let q := (executableCover n T).1
  let W := deploymentWidth g x
  let cv := (RedrawRuntime.Binary.coverWords n.bits T.bits).1
  let src := fun e => Binary.InitialLabels.source W cv hist e
  let rows := fun e => Binary.InitialLabels.inputRow (src e) (edgeKey e)
  let init := initState hmn plan.policy.price q hist
  let stored := installedQueueTables ((queueOrder m n).map edgeKey) (i.tables (deploymentHeight g x)).1
  (installedQueueStart stored).1=queueFlags edgeKey init ∧ Labels.Represents edgeKey init.labels rows ∧
    (∀ e : MainRegret.Edge m n, let b := coverIndex hmn e
      let tape := RedrawRuntime.Binary.countTable (fun _ _ : Fin (s e+1) => 0)
      replayPackets (edgeKey e) (none,tape) (firstPacket hmn b s hist::laterPackets hmn b s q hist)=
        (some (finalState (hist e).1 q (hist e).2).val.bits,
          (RedrawRuntime.Binary.keys (s e+1)).map fun k =>
            RedrawRuntime.Binary.CounterCell.mk k.1.val.bits k.2.val.bits (observedCounts hist e k.1 k.2))) ∧
    (∀ e, let machine := Binary.InitialLabels.labelMachine
      Runs machine.program (singletonStore machine.input (Binary.InitialLabels.code (src e)))
        (singletonStore machine.output (prodCode id id
          (Binary.wordCells (rows e).id,Binary.wordCells (rows e).age)))
        (Binary.InitialLabels.ticks (src e))) ∧
    ∀ y : InitState plan.policy.price,
      (y.todo.card=0 → (queueHead (queueFlags edgeKey y)).1=none) ∧
      (queueHead (queueFlags edgeKey y)).2≤(queueStartPolynomial g).eval x

end RestlessMatchings.NativeSolver
