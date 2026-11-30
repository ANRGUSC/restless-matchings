import SolverAudit.LearnerStart
import SolverAudit.LearnerExplore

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

theorem clearingStepImplementation (hmn : m ≤ n) (S R : ℕ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ht : 0<T)
    (hs : ∀ e, s e+1 ≤ S)
    (i : DeploymentAt g calls s fit r hr plan (learnerInputSize m n S R T ρ p₀)) :
    ClearingStepImplementation hmn S R i ((clearingStepPolynomial g).eval (learnerInputSize m n S R T ρ p₀)) := by
  unfold ClearingStepImplementation
  intro x H W w users order tables y active input current edge pending play
  obtain ⟨edges,vertices,states,high,word,level⟩ := sourceShape m n S R T g ρ p₀ h0 h1 ht
  change m*n ≤ H at edges
  change m+n ≤ H at vertices
  change S ≤ H at states
  change H < W at high
  change W=(slotWidthPolynomial g).eval x at word
  change H=(finalSizePolynomial g).eval x at level
  have wide (e : Edge m n) : (edgeKey e).1.length ≤ W ∧ (edgeKey e).2.length ≤ W :=
    (current e).2.2.2
  have que := (i.queueExecution H hmn edges (fun e => (Nat.le_succ _).trans ((hs e).trans states)) edgeKey
    edgeKey_injective wide).2.2 y
  have headTime : (queueHead pending).2 ≤ learnerQueueBudget H W := que.1
  obtain ⟨head,run⟩ := que.2.2 active
  change (queueHead pending).1=some (edgeKey edge) at head
  let block := clearingBlock (Word.ofNat w n) (Word.ofNat w edge.1.val) (Word.ofNat w edge.2.val)
  let assigned := assignmentWords (Word.ofNat w n) block.1 users
  have act := (explorationAt m n S R T hmn ρ p₀).2 edge
  have assignTime : block.2+assigned.2 ≤ exploreSlotPolynomial.eval x := act.2.2
  have realPlay : play = (assigned.1,(queueHead pending).2+(4*w+1)+(4*w+1)+block.2+assigned.2+4) := by
    simp only [play,clearingPlay,head,edgeKey,Binary.loadLane_spec,RedrawRuntime.Binary.bitval,block,assigned]
  refine ⟨(congrArg (fun a : List (Word w) × ℕ => a.1.map Word.value) realPlay).trans act.2.1,?_⟩
  intro observed v next feedback out
  let code := fun (e : Edge m n) (j : Fin (s e+1)) => Word.ofNat W j.val
  have fits (e j) : (code e j).value=j.val := fromNat_exact (j.isLt.trans_le ((hs e).trans
    (states.trans (high.trans Nat.lt_two_pow_self).le)))
  have one : (Word.ofNat W 1).value=1 := fromNat_exact (Nat.one_lt_two_pow (by omega))
  have allKeys : (feedback.map Prod.fst).Nodup := by
    simp only [feedback,clearingFeedback,List.map_map]
    apply (List.nodup_finRange m).map
    intro a b same
    exact congrArg Prod.fst (edgeKey_injective same)
  have matchEdge : (edge.1,coveringAssignment hmn edge edge.1)=edge := by
    apply Prod.ext
    · rfl
    · exact (coverIndex_spec hmn edge _).mpr rfl
  have present : (edgeKey edge, code edge v) ∈ feedback := by
    apply List.mem_map.mpr
    exact ⟨edge.1,by simp,congrArg (fun (j : Edge m n) => (edgeKey j,Word.ofNat W (observed j).val)) matchEdge⟩
  have sample := Labels.lookupMember _ _ _ allKeys present
  have scan := Labels.lookupCost (edgeKey edge) feedback W (wide edge).1 (wide edge).2
  have nfb : feedback.length=m := by simp [feedback,clearingFeedback]
  have mx : m ≤ x := by dsimp only [x,learnerInputSize]; omega
  have scanTime : (Labels.rowLookup (edgeKey edge) feedback).2 ≤ 1+(2*W+4)*x := by
    apply scan.trans; rw [nfb]; gcongr
  have labels := Labels.refreshClearing (Word.ofNat W 1) one edgeKey edgeKey_injective code fits y.labels input
    current edge v feedback allKeys present order
  let saved := Labels.updateLabels (Word.ofNat W 1) [edgeKey edge] feedback (order.map input)
  let todo := installedQueueAttempt (Word.ofNat W 1) tables pending (code edge v)
  have selected := run v
  have answer : out=(todo.1,todo.2.1,saved.1,(queueHead pending).2+
      (Labels.rowLookup (edgeKey edge) feedback).2+todo.2.2+saved.2+4) := by
    simp only [out,clearingReport,head,Option.getD_some,sample,todo,saved]
  rw [answer]
  refine ⟨selected.1,selected.2.1,⟨_,labels.1,labels.2.1⟩,?_⟩
  let count := 2*finalSizePolynomial g
  have orderLen : order.length=m*n := by simp [order,queueOrder]
  have ct : count.eval x=2*H := by simp [count,level]
  have regs := Labels.registerCostPolynomial (x:=x) (slotWidthPolynomial g) count word.le
    (show order.length ≤ count.eval x by rw [ct,orderLen]; omega)
    (show 1 ≤ count.eval x by have := NeZero.pos m; rw [ct]; omega)
    (show feedback.length ≤ count.eval x by rw [ct,nfb]; omega)
  have regTime : saved.2 ≤ (Labels.registerPolynomial (slotWidthPolynomial g) count).eval x :=
    labels.2.2.trans regs
  have Q : learnerQueueBudget H W=(queueStartPolynomial g).eval x := by
    simp [learnerQueueBudget,queueStartPolynomial,level,word]
  have todoTime : todo.2.2 ≤ (queueStartPolynomial g).eval x := selected.2.2.trans_eq Q
  have headBound := headTime.trans_eq Q
  have playTime := congrArg Prod.snd realPlay
  change play.2=(queueHead pending).2+(4*w+1)+(4*w+1)+block.2+assigned.2+4 at playTime
  change play.2+((queueHead pending).2+(Labels.rowLookup (edgeKey edge) feedback).2+todo.2.2+saved.2+4) ≤ _
  simp only [clearingStepPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X]
  change _ ≤ 3*(queueStartPolynomial g).eval x+exploreSlotPolynomial.eval x+8*(x+2)+10+
    (1+(2*(slotWidthPolynomial g).eval x+4)*x)+(Labels.registerPolynomial (slotWidthPolynomial g) count).eval x
  rw [←word]
  dsimp only [w] at playTime
  omega

#print axioms clearingStepImplementation
end RestlessMatchings.NativeSolver
