import SolverAudit.LearnerInstalled
import SolverAudit.BPMQueue
import Proofs.RedrawRuntimeLabels
import Proofs.RedrawRuntimeQueue

namespace RestlessMatchings.NativeSolver
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Planning BPM BPMRuntime

def learnerQueueBudget (H W : ℕ) := 200*(H+1)^2*(W+1)

abbrev QueueTables (W : ℕ) := List (MatchingCost.Edge × List (StoredState W))

def installedQueueTables {W} (keys : List MatchingCost.Edge) (tables : List (List (StoredState W))) : QueueTables W :=
  keys.zip tables

/-- Scan the saved models and store the positive-excess bit alongside
each key. The charge includes writing the keyed copy of the tables. -/
def installedQueueStart {W} : QueueTables W → List QueueCell × ℕ
  | [] => ([],1)
  | (key,states)::tail =>
    let result := installedQueueStart tail
    (⟨key,(states.head?.map StoredState.retained).getD false⟩::result.1,
      result.2+2*key.1.length+2*key.2.length+states.length*(W+4)+8)

def installedQueueAttempt {W} (one : Word W) (tables : QueueTables W) (pending : List QueueCell) (sample : Word W) :
    Option (MatchingCost.Edge × Bool) × List QueueCell × ℕ :=
  let head := queueHead pending
  match head.1 with
  | none => (none,pending,head.2+1)
  | some key =>
    let found := RedrawRuntime.Labels.rowLookup key tables
    let flag := Binary.clearHead one key (found.1.getD []) sample
    let next := updateQueue key flag.2.1 pending
    (some (key,flag.2.1),next.1,head.2+found.2+flag.2.2+next.2+4)

def queueFlags {m n} {S : Edge m n → Type} {p : Prices S} (key : Edge m n → MatchingCost.Edge)
    (y : InitState p) := (queueOrder m n).map fun e => QueueCell.mk (key e) (decide (e∈y.todo))

private theorem startRows {W H I} (key : I → MatchingCost.Edge) (table : I → List (StoredState W))
    (active : I → Bool) (keep : ∀ i,(table i |>.head?.map StoredState.retained).getD false=active i)
    (width : ∀ i,(key i).1.length ≤ W ∧ (key i).2.length ≤ W) (states : ∀ i,(table i).length ≤ H+1)
    (es : List I) :
    let pairs := es.map (fun j => (key j,table j))
    (installedQueueStart pairs).1=es.map (fun j => QueueCell.mk (key j) (active j)) ∧
      (installedQueueStart pairs).2 ≤ 1+es.length*(4*W+(H+1)*(W+4)+8) := by
  induction es with
  | nil => simp [installedQueueStart]
  | cons i es ih =>
    simp only [List.map_cons,installedQueueStart,keep,ih.1,List.length_cons,Nat.succ_mul]
    have s := Nat.mul_le_mul_right (W+4) (states i)
    obtain ⟨l,r⟩ := width i
    exact ⟨trivial,by linarith only [s,l,r,ih.2]⟩

private theorem noHead {m n} {S : Edge m n → Type} {p : Prices S} (y : InitState p)
    (empty : y.todo.card=0) (key : Edge m n → MatchingCost.Edge) :
    (queueHead (queueFlags key y)).1=none := by
  have loop (es : List (Edge m n)) : (queueHead (es.map fun j => QueueCell.mk (key j) false)).1=none := by
    induction es with
    | nil => rfl
    | cons j js ih => simp [queueHead,ih]
  simpa [queueFlags,Finset.card_eq_zero.mp empty] using loop (queueOrder m n)

variable {m n D T : ℕ} [NeZero m] [NeZero n] {g : Binary.Engine} {calls : g.Calls} {s : Edge m n → ℕ} {ρ p₀ : ℚ}
  {fit : ∀ e, Fit (Fin (s e+1)) ρ p₀} {r : ∀ e, Fin (s e+1) → ℚ} {hr : ∀ e, UnitTest (fun i => (r e i:ℝ))}
  {plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e))} {b B : ℕ}

theorem InstalledPlan.queueExecution (i : InstalledPlan g calls s fit r hr plan b B) (H : ℕ)
    (hmn : m ≤ n) (edges : m*n ≤ H) (states : ∀ e, s e ≤ H)
    (key : Edge m n → MatchingCost.Edge) (inject : Function.Injective key)
    (width : ∀ e,(key e).1.length ≤ Binary.PriceLayout.finalWidth H b B ∧
      (key e).2.length ≤ Binary.PriceLayout.finalWidth H b B) :
    let W := Binary.PriceLayout.finalWidth H b B
    let one := Word.ofNat W 1
    let tables := installedQueueTables ((queueOrder m n).map key) (i.tables H).1
    let init := installedQueueStart tables
    init.2 ≤ learnerQueueBudget H W ∧
      (∀ q (hist : Data (fun e => Fin (s e+1)) q), init.1=queueFlags key (initState hmn plan.policy.price q hist)) ∧
      ∀ y : InitState plan.policy.price,
        let pending := queueFlags key y
        (queueHead pending).2 ≤ learnerQueueBudget H W ∧
        (y.todo.card=0 → (queueHead pending).1=none) ∧
        ∀ active : 0<y.todo.card,
        let edge := firstRemaining y
        (queueHead pending).1=some (key edge) ∧
        ∀ v : Fin (s edge+1),
        let result := installedQueueAttempt one tables pending (Word.ofNat W v.val)
        result.1=some (key edge,decide (0 ≤ plan.policy.price.drift edge v)) ∧
          result.2.1=queueFlags key (stepInit y edge (first_mem y active) v) ∧ result.2.2 ≤ learnerQueueBudget H W := by
  intro W one tables init
  let order := queueOrder m n
  let source := fun e => savedEdgeTable W (i.rows e)
  let state := fun e => (source e).1
  have saved := (saveGraphTablesOn source (fun j => (source j).2) (fun _ => le_rfl) order).1
  have keyed : tables=order.map (fun j => (key j,state j)) := by
    change (order.map key).zip (storeGraphTables (order.map source)).1 = _
    rw [saved]
    induction order with
    | nil => rfl
    | cons j js ih => simp only [List.map_cons,List.zip_cons_cons,ih]; rfl
  have len : order.length=m*n := by simp [order,queueOrder]
  have numbers (e : Edge m n) := Binary.savedQueueHead (i.rows e) W
  have primal (e : Edge m n) : plan.out.primal e= ((learnerLayout (fit e) (r e) (hr e) D).answer g calls
      (plan.out.left e.1+plan.out.right e.2) (add_nonneg (plan.out.left_nonneg _) (plan.out.right_nonneg _))).x :=
    plan.reads e
  have weight (e : Edge m n) : plan.policy.price.w e=((i.rows e).excess:ℝ) := (plan.weights e).trans (by rw [primal]; rfl)
  have keep (e) : ((state e).head?.map StoredState.retained).getD false = decide (0<plan.policy.price.w e) := by
    rw [weight]; exact (numbers e).2
  have initial := startRows key state _ keep width (fun j => (numbers j).1.le.trans (Nat.add_le_add_right (states j) 1)) order
  have poly₁ : 1+order.length*(4*W+(H+1)*(W+4)+8) ≤ learnerQueueBudget H W := by
    rw [len]; unfold learnerQueueBudget
    apply (Nat.add_le_add_left (Nat.mul_le_mul_right _ edges) _).trans
    nlinarith only [Nat.zero_le H,Nat.zero_le W,Nat.zero_le (H*W),Nat.zero_le (H^2),Nat.zero_le (H^2*W)]
  refine ⟨?_,?_,?_⟩
  · change (installedQueueStart tables).2 ≤ _; rw [keyed]; exact initial.2.trans poly₁
  · intro q hist
    change (installedQueueStart tables).1=_
    rw [keyed,initial.1]
    simp [queueFlags,initState,order]
  intro y pending
  obtain ⟨first,headCost,update⟩ := queueWordExecution m n y W key inject width
  have allCost : 1+m*n*(2*W+2) + (1+(2*W+4)*(m*n)) + (7*W+18+(H+2)*(20*W+12)) +
      (1+m*n*(4*W+8))+4 ≤ learnerQueueBudget H W := by
    unfold learnerQueueBudget
    apply (show _ ≤ 1+H*(2*W+2)+(1+(2*W+4)*H)+(7*W+18+(H+2)*(20*W+12))+(1+H*(4*W+8))+4 by gcongr).trans
    nlinarith only [Nat.zero_le H,Nat.zero_le W,Nat.zero_le (H*W),Nat.zero_le (H^2),Nat.zero_le (H^2*W)]
  refine ⟨headCost.trans (by omega),fun empty => noHead y empty key,?_⟩
  intro active edge
  have head : (queueHead pending).1=some (key edge) := first active
  refine ⟨head,?_⟩
  intro v result
  have distinct : (tables.map Prod.fst).Nodup := by
    rw [keyed,List.map_map]
    exact ((List.nodup_finRange _).map finProdFinEquiv.symm.injective).map inject
  have member : (key edge,state edge)∈tables := by rw [keyed]; exact List.mem_map.mpr ⟨edge,queueOrder_mem edge,rfl⟩
  have found := RedrawRuntime.Labels.lookupMember (key edge) (state edge) tables distinct member
  have lookup := RedrawRuntime.Labels.lookupCost (key edge) tables W (width edge).1 (width edge).2
  have size : tables.length=m*n := by simp [keyed,len]
  rw [size] at lookup
  have wide : stateWidth (s edge) (i.rows edge).bits ≤ W := by
    change stateWidth (s edge) (b+B) ≤ Binary.PriceLayout.finalWidth H b B
    apply (show stateWidth (s edge) (b+B) ≤ stateWidth H (b+B) by dsimp [stateWidth]; gcongr; exact states edge).trans
    dsimp [Binary.PriceLayout.finalWidth]; omega
  have room : H < W := by dsimp [W,Binary.PriceLayout.finalWidth]; omega
  have oneVal : one.value=1 := fromNat_exact (Nat.one_lt_two_pow (by omega))
  have stateVal : (Word.ofNat W v.val).value=v.val := fromNat_exact (by
    have lim := v.isLt; have := states edge; have := Nat.lt_two_pow_self (n:=W); omega)
  have test := (readSolvedPlan (s edge) D (i.K edge) (i.rows edge) W wide).2 v one (Word.ofNat W v.val) one
    (key edge) oneVal stateVal
  let flag := Binary.clearHead one (key edge) (state edge) (Word.ofNat W v.val)
  have drift : plan.policy.price.drift edge v=(i.K edge).drift (fun j => (normalizedPotential (i.rows edge).potential j:ℝ)) v := by
    rw [plan.drift,primal]
    have wts j k := (i.rows edge).weights j k
    simp only [ThresholdData.drift,edgeDrift,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,wts]
    rfl
  have actual : flag.2.1=decide (0 ≤ plan.policy.price.drift edge v) := by
    dsimp only [flag,Binary.clearHead]
    rw [show (resolvedSlotRow one (Word.ofNat W v.val) one (key edge) (state edge)).1.negative =
      decide ((i.K edge).drift (fun j => (normalizedPotential (i.rows edge).potential j:ℝ)) v<0) from test.2.2.2.1,←drift]
    by_cases lt : plan.policy.price.drift edge v < 0
    · simp [lt,not_le.mpr lt]
    · simp [lt,le_of_not_gt lt]
  have charge : flag.2.2 ≤ 7*W+18+(H+2)*(20*W+12) := by
    have z := test.2.2.2.2.2
    have mono := Nat.mul_le_mul_right (20*W+12) (Nat.add_le_add_right (states edge) 2)
    change (resolvedSlotRow one (Word.ofNat W v.val) one (key edge) (state edge)).2 ≤ _ at z
    dsimp only [flag,Binary.clearHead]; omega
  obtain ⟨tystep,tcost⟩ := update edge (first_mem y active) v flag.2.1 actual
  change (updateQueue (key edge) flag.2.1 pending).2 ≤ _ at tcost
  change (queueHead pending).2 ≤ _ at headCost
  dsimp only [result,installedQueueAttempt]
  simp only [head,found,Option.getD_some]
  exact ⟨congrArg (fun f => some (key edge,f)) actual,tystep,
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add headCost lookup) charge) tcost) 4).trans allCost⟩

#print axioms InstalledPlan.queueExecution
end RestlessMatchings.NativeSolver
