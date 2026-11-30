import SolverAudit.Statements.LearnerStart

namespace RestlessMatchings.NativeSolver
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Planning BPM BPMRuntime Polynomial

/-- Read the selected endpoints from the queue itself before issuing the cyclic assignment. -/
def clearingPlay {w} (n : Word w) (users : List (Word w)) (pending : List QueueCell) :
    List (Word w) × ℕ :=
  let head := queueHead pending
  match head.1 with
  | none => ([],head.2+1)
  | some key =>
    let left := Binary.loadLane w key.1
    let right := Binary.loadLane w key.2
    let block := clearingBlock n left.1 right.1
    let out := assignmentWords n block.1 users
    (out.1,head.2+left.2+right.2+block.2+out.2+4)

/-- Channel feedback includes every played edge. Look up the designated row,
then write both the clearing queue and all of the virtual state registers. -/
def clearingReport {W} (one : Word W) (tables : QueueTables W) (pending : List QueueCell)
    (feedback : List (MatchingCost.Edge × Word W)) (old : List (SlotInput W)) :
    Option (MatchingCost.Edge × Bool) × List QueueCell × List (SlotInput W) × ℕ :=
  let head := queueHead pending
  let key := head.1.getD ([],[])
  let sample := Labels.rowLookup key feedback
  let todo := installedQueueAttempt one tables pending (sample.1.getD one)
  let labels := Labels.updateLabels one [key] feedback old
  (todo.1,todo.2.1,labels.1,head.2+sample.2+todo.2.2+labels.2+4)

def clearingFeedback {m n} [NeZero n] {s : Edge m n → ℕ} (W : ℕ) (hmn : m ≤ n)
    (e : Edge m n) (observed : ∀ j, Fin (s j+1)) :=
  (List.finRange m).map fun j =>
    let played : Edge m n := (j,coveringAssignment hmn e j)
    (edgeKey played,Word.ofNat W (observed played).val)

noncomputable def clearingStepPolynomial (g : Binary.Engine) : Polynomial ℕ :=
  3*queueStartPolynomial g+exploreSlotPolynomial+8*(X+2)+10+
    (1+(2*slotWidthPolynomial g+4)*X)+Labels.registerPolynomial (slotWidthPolynomial g) (2*finalSizePolynomial g)

variable {m n D T : ℕ} [NeZero m] [NeZero n] {g : Binary.Engine} {calls : g.Calls}
  {s : Edge m n → ℕ} {ρ p₀ : ℚ} {fit : ∀ e, Fit (Fin (s e+1)) ρ p₀}
  {r : ∀ e, Fin (s e+1) → ℚ} {hr : ∀ e, UnitTest (fun i => (r e i:ℝ))}
  {plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e))}

def ClearingStepImplementation (hmn : m ≤ n) (S R : ℕ)
    (i : DeploymentAt g calls s fit r hr plan (learnerInputSize m n S R T ρ p₀)) (budget : ℕ) : Prop :=
  let x := learnerInputSize m n S R T ρ p₀
  let H := deploymentHeight g x
  let W := deploymentWidth g x
  let w := x+2
  let users := (List.finRange m).map (fun j => Word.ofNat w j.val)
  let order := queueOrder m n
  let tables := installedQueueTables (order.map edgeKey) (i.tables H).1
  ∀ (y : InitState plan.policy.price) (active : 0<y.todo.card) (input : Edge m n → SlotInput W),
    Labels.Represents edgeKey y.labels input →
    let edge := firstRemaining y
    let pending := queueFlags edgeKey y
    let play := clearingPlay (Word.ofNat w n) users pending
    play.1.map Word.value=(List.finRange m).map (fun j => (coveringAssignment hmn edge j).val) ∧
    ∀ observed : ∀ j, Fin (s j+1),
      let v := observed edge
      let next := stepInit y edge (first_mem y active) v
      let feedback := clearingFeedback W hmn edge observed
      let out := clearingReport (Word.ofNat W 1) tables pending feedback (order.map input)
      out.1=some (edgeKey edge,decide (0 ≤ plan.policy.price.drift edge v)) ∧
        out.2.1=queueFlags edgeKey next ∧
        (∃ rows, Labels.Represents edgeKey next.labels rows ∧ out.2.2.1=order.map rows) ∧
        play.2+out.2.2.2 ≤ budget

end RestlessMatchings.NativeSolver
