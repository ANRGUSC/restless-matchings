import SolverAudit.LearnerGraph
import SolverAudit.EngineDeploy
import Proofs.RedrawRuntimeSavedSlot
import Proofs.RedrawRuntimeThresholdWidth

namespace RestlessMatchings.NativeSolver
open OAI.Optimization.LinearProgramming.RAM
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Planning BPM BPMRuntime

def numberedTables {m n W} {s : Edge m n → ℕ} {D} {K : ∀ e, ThresholdData (Fin (s e+1)) (Fin D)}
    (rows : ∀ e, SolvedEdge (K e)) :=
  storeGraphTables ((learnerOrder m n).map (fun e => savedEdgeTable W (rows e)))

def paddedSlotBudget (h W : ℕ) :=
  6+h*(5*W+16+(h+2)*(20*W+12)+13*W+12+(2*W+3)*(2*h)+2+(2*W+3)*(3*h))

def PaddedSlotImplements {m n W : ℕ} {s : Edge m n → ℕ} {p : Prices (fun e => Fin (s e+1))}
    (sched : Schedule p Prod.fst Prod.snd) (tables : List (List (StoredState W))) (budget : ℕ) : Prop :=
  ∀ (z : {z // p.Valid Prod.fst Prod.snd z}) (l : Fin m → List Bool) (r : Fin n → List Bool),
    Function.Injective l → Function.Injective r → ∀ input : Edge m n → SlotInput W,
    (∀ e, (input e).id.value=(z.val e).1.val ∧ (input e).age.value=min (age z.val e) (2^W-1) ∧
      (input e).edge=(l e.1,r e.2) ∧ (input e).edge.1.length ≤ W ∧ (input e).edge.2.length ≤ W) →
    let out := runPaddedSlot (Word.ofNat W 1) ((learnerOrder m n).map input) tables
    let key := fun e : Edge m n => (l e.1,r e.2)
    out.1.toFinset=(sched.choose z).image key ∧ out.2.1.toFinset=(sched.pad z).image key ∧ out.2.2 ≤ budget

theorem nativePriorityDeployment {m n D T h b B : ℕ} [NeZero m] [NeZero n] (hmn : m ≤ n)
    (g : Binary.Engine) (calls : g.Calls) (s : Edge m n → ℕ) {ρ p₀ : ℚ} (hp : 0 < p₀) (hρ : ρ < 1)
    (hd : 0 < D) (edges : m*n ≤ h) (states : ∀ e, s e ≤ h) (ages : D ≤ h)
    (fit : ∀ e, Fit (Fin (s e+1)) ρ p₀) (r : ∀ e, Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ)))
    (plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e))) :
    let a := fun e => learnerLayout (fit e) (r e) (hr e) D
    let q := fun e : Edge m n => plan.out.left e.1+plan.out.right e.2
    let W := Binary.PriceLayout.finalWidth h b B
    ∀ (fits : ∀ e, (Fraction.ofRat (q e)).Fits b) (fields : ∀ e, (a e).inputBounds b)
      (sizes : ∀ e, Binary.PriceLayout.outWidth g (s e) D b ≤ B),
      (∀ i, (Fraction.ofRat (plan.out.left i)).Fits b) → (∀ j, (Fraction.ofRat (plan.out.right j)).Fits b) →
    ∃ (K : ∀ e, ThresholdData (Fin (s e+1)) (Fin D)) (model : ∀ e, RationalEndpoints (K e))
      (align : ∀ e, (model e).model = (a e).model),
      let rows := fun e => (a e).finalRow g calls (model e) (align e) (q e)
        (add_nonneg (plan.out.left_nonneg _) (plan.out.right_nonneg _)) (fits e) (fields e) (sizes e)
      let table := numberedTables (W:=W) rows
      (∑ e : Edge m n, (Binary.PriceLayout.endpointTicks (plan.out.left e.1) (plan.out.right e.2)+(a e).finalPass g b B (q e)))+
        table.2 ≤ Binary.PriceLayout.setupBudget g h b B ∧
      PaddedSlotImplements plan.policy.selector table.1 (paddedSlotBudget h W) := by
  classical
  intro a q W fits fields sizes left right
  choose K rew _ _ age factors weights using fun e =>
    capped_representation_data (fit e) (fun i => (r e i:ℝ)) D hd hρ hp
  let model (e : Edge m n) : RationalEndpoints (K e) :=
    ⟨(a e).model,age e,fun i => congrFun (rew e) i,factors e,weights e⟩
  refine ⟨K,model,fun _ => rfl,?_⟩
  intro rows table
  let base (e : Edge m n) := solvedEdgeOfOutput (K e) (a e).model (q e) (plan.out.primal e) (plan.out.dual e)
    (age e) (fun i => congrFun (rew e) i) (factors e) (weights e) (plan.out.best e)
  have read (e : Edge m n) : plan.out.primal e =
      ((a e).answer g calls (q e) (add_nonneg (plan.out.left_nonneg _) (plan.out.right_nonneg _))).x := plan.reads e
  have w (e) : plan.policy.price.w e=((rows e).excess:ℝ) := (plan.weights e).trans (by rw [read]; rfl)
  have th (e i) : plan.policy.price.threshold e i=(rows e).time i := by
    rw [plan.threshold]
    change (base e).time i=(rows e).time i
    apply threshold_same_output (base e) (rows e) rfl
    · change plan.out.primal e none = _; rw [read]; rfl
    · change (fun j => plan.out.primal e (some j)) = _; rw [read]; rfl
  have drift (e i) : plan.policy.price.drift e i = (K e).drift (fun j => (normalizedPotential (rows e).potential j:ℝ)) i := by
    rw [plan.drift,read]
    simp only [ThresholdData.drift,edgeDrift,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,weights]
    rfl
  have wide (e) : stateWidth (s e) (rows e).bits ≤ W := by
    change stateWidth (s e) (b+B) ≤ Binary.PriceLayout.finalWidth h b B
    apply (show stateWidth (s e) (b+B) ≤ stateWidth h (b+B) by dsimp only [stateWidth]; gcongr; exact states e).trans
    dsimp only [Binary.PriceLayout.finalWidth]; omega
  have one : (Word.ofNat W 1).value=1 := fromNat_exact (by apply Nat.one_lt_two_pow; dsimp [W,Binary.PriceLayout.finalWidth]; omega)
  let init := 1+(h+1)*(stateRowBudget h h W+4*W+7)
  have block (e) : 1+(s e+1)*(stateRowBudget (s e) D (stateWidth (s e) (rows e).bits)+4*W+7) ≤ init := by
    dsimp only [init,stateRowBudget,wordPrimitiveBudget]
    gcongr <;> first | exact states e | exact wide e | exact ages
  have cover (e : Edge m n) : e ∈ learnerOrder m n := queueOrder_mem e
  have card : Fintype.card (Fin m) ≤ Fintype.card (Fin n) := by simpa using hmn
  have execution := learnerSavedSlot s (fun _ => D) K rows plan.policy.price plan.policy.selector (learnerOrder m n)
    cover card plan.priority w drift th W h init _ one wide states block
  have len : (learnerOrder m n).length=m*n := by simp [learnerOrder]
  refine ⟨?_,?_⟩
  · have tableCost : table.2 ≤ 1+h*Binary.PriceLayout.tableBudget h b B := by
      apply execution.1.trans
      rw [len]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ edges) _
    let bound := OAI.ExactQuantumFactoring.BitStackProgram.Procedure.ratAdd.bound.eval (64*(b+1)+32)+
      Binary.PriceLayout.finalPassBudget g h b B
    have each (e : Edge m n) : Binary.PriceLayout.endpointTicks (plan.out.left e.1) (plan.out.right e.2)+
        (a e).finalPass g b B (q e) ≤ bound :=
      Nat.add_le_add (Binary.PriceLayout.endpointTicks_spec _ _ (left _) (right _)).1
        ((a e).finalPass_spec g calls (q e) (add_nonneg (plan.out.left_nonneg _) (plan.out.right_nonneg _))
          (states e) ages (fits e) (fields e)).1
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => each e)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at total
    exact (Nat.add_le_add (total.trans (Nat.mul_le_mul_right bound edges)) tableCost).trans_eq (by
      dsimp [bound,Binary.PriceLayout.setupBudget]; omega)
  · intro z l r il ir input ok
    obtain ⟨eq,fill,time⟩ := execution.2 z l r il ir input ok
    refine ⟨eq,fill,time.trans ?_⟩
    rw [len]
    dsimp only [paddedSlotBudget]
    gcongr

#print axioms nativePriorityDeployment
end RestlessMatchings.NativeSolver
