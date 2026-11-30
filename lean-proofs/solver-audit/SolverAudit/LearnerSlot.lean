import SolverAudit.LearnerDeploy
import Proofs.RedrawRuntimeLabels

namespace RestlessMatchings.NativeSolver
open Planning BPM BPMRuntime RedrawRuntime RedrawRegret MainRegret Prediction Polynomial

def WithSlotFeedback {m n W : ℕ} {s : MainRegret.Edge m n → ℕ} {p : Prices (fun e => Fin (s e+1))}
    (sched : Schedule p Prod.fst Prod.snd) (tables : List (List (StoredState W))) (budget : ℕ) : Prop :=
  ∀ (z : {z // p.Valid Prod.fst Prod.snd z}) (l : Fin m → List Bool) (r : Fin n → List Bool),
    Function.Injective l → Function.Injective r →
    let key := fun e : MainRegret.Edge m n => (l e.1,r e.2)
    ∀ input : MainRegret.Edge m n → SlotInput W, Labels.Represents key z.val input →
    let one := Word.ofNat W 1
    let order := learnerOrder m n
    let out := runPaddedSlot one (order.map input) tables
    out.1.toFinset=(sched.choose z).image key ∧ out.2.1.toFinset=(sched.pad z).image key ∧
    ∀ obs : Observations (fun e => Fin (s e+1)) (sched.choose z).toList,
    ∀ feedback : List (MatchingCost.Edge × Word W), (feedback.map Prod.fst).Nodup →
    (feedback.map Prod.fst).toFinset=out.2.1.toFinset →
    (∀ y∈Labels.observations key (fun _ i => Word.ofNat W i.val) (sched.choose z).toList obs,y∈feedback) →
    let next := Labels.updateLabels one out.1 feedback (order.map input)
    (∃ row, Labels.Represents key (after z.val (sched.choose z) obs) row ∧ next.1=order.map row) ∧
      out.2.2+next.2 ≤ budget

theorem withSlotFeedback {m n W x : ℕ} {s : MainRegret.Edge m n → ℕ} {p : Prices (fun e => Fin (s e+1))}
    (sched : Schedule p Prod.fst Prod.snd) (tables : List (List (StoredState W)))
    (width count clock : Polynomial ℕ) (unit : 1 < 2^W) (states : ∀ e, s e < 2^W)
    (fit : W ≤ width.eval x) (edges : 2*(m*n) ≤ count.eval x)
    (run : PaddedSlotImplements sched tables (clock.eval x)) :
    WithSlotFeedback sched tables ((clock+Labels.registerPolynomial width count).eval x) := by
  intro z l r il ir key input memory one order out
  have core := run z l r il ir input (fun e => by
    obtain ⟨a,b,c,d,f⟩ := memory e
    exact ⟨a,b,c,c ▸ d,c ▸ f⟩)
  refine ⟨core.1,core.2.1,?_⟩
  intro obs feedback distinct returns agree next
  have unique : Function.Injective key := by
    intro a b eqn
    exact Prod.ext (il (congrArg Prod.fst eqn)) (ir (congrArg Prod.snd eqn))
  let code := fun (e : MainRegret.Edge m n) (i : Fin (s e+1)) => Word.ofNat W i.val
  have represent (e i) : (code e i).value=i.val :=
    fromNat_exact ((Nat.le_of_lt_succ i.isLt).trans_lt (states e))
  have refresh := Labels.refreshAfter one (fromNat_exact unit) key unique code represent z.val input memory
    (sched.choose z) obs out.1 core.1 feedback distinct agree order
  refine ⟨⟨_,refresh.1,refresh.2.1⟩,?_⟩
  have len : order.length=m*n := by simp [order,learnerOrder]
  have design : out.1.length ≤ 2*(m*n) := by
    let rows := (gatherSlotRows one (order.map input) tables).1
    change (slotPlan rows).1.length ≤ _
    apply (designatedListLength rows).trans
    have eqn := gatheredSlotLength one (order.map input) tables
    rw [List.length_map,len] at eqn
    exact Nat.mul_le_mul_left 2 (eqn.le.trans (min_le_left _ _))
  have le : feedback.length ≤ m*n := by
    calc
      feedback.length = (feedback.map Prod.fst).length := (List.length_map _).symm
      _ = (feedback.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup distinct).symm
      _ = ((sched.pad z).image key).card := by rw [returns,core.2.1]
      _ ≤ (sched.pad z).card := Finset.card_image_le
      _ ≤ m*n := by simpa using (sched.pad z).card_le_univ
  have bound := Labels.registerCostPolynomial width count fit
    ((show order.length≤2*(m*n) by rw [len]; omega).trans edges) (design.trans edges)
    (le.trans (by omega))
  rw [Polynomial.eval_add]
  exact Nat.add_le_add core.2.2 (refresh.2.2.trans bound)

#print axioms withSlotFeedback
end RestlessMatchings.NativeSolver
