import SolverAudit.BPMStatement
import Proofs.CorrectedBPM

namespace RestlessMatchings.NativeSolver.Binary
open Polynomial Planning Planning.BPMRuntime Planning.BPM CorrectedPricing
open OAI.ExactQuantumFactoring.BitStackProgram
open scoped BigOperators

private theorem vertexName_injective {n W : ℕ} (fits : n ≤ 2^W) :
    Function.Injective (vertexName W (n:=n)) := by
  intro i j eq
  have vals := congrArg binaryValue eq
  simp only [vertexName,(wordCells_spec _).1] at vals
  rw [fromNat_exact (i.isLt.trans_le fits),fromNat_exact (j.isLt.trans_le fits)] at vals
  exact Fin.ext vals

private theorem updatedLabels {u v e W} {s : Fin e → ℕ} (wide : 1 < 2^W)
    (left : Fin e → Fin u) (right : Fin e → Fin v) (z : Labels (fun j => Fin (s j+1)))
    (es : List (Fin e)) (obs : Prediction.Observations (fun j => Fin (s j+1)) es) :
    let one := Word.ofNat W 1
    let cap := Word.ofNat W (2^W-1)
    let inputs := labelInput W left right z
    let fb := slotFeedback W es obs
    let next := refreshInputs one cap (List.ofFn fun j => (inputs j,fb j))
    let z' := BiasPerturbation.nextLabel (aged z) (fun _ x => (x,0)) es obs
    next.1=List.ofFn (labelInput W left right z') ∧ next.2 ≤ 1+e*(28*W+19) := by
  intro one cap inputs fb next z'
  have cv : cap.value=2^W-1 := fromNat_exact (by omega)
  have small (n : ℕ) : min n (2^W-1) < 2^W := (min_le_right _ _).trans_lt (by omega)
  have hx := refreshSlot one cap (fromNat_exact wide) (by omega) z es obs inputs
    (fun _ => rfl) (fun j => by rw [cv]; exact fromNat_exact (small _))
  refine ⟨hx.1.trans ?_,hx.2.1⟩
  apply congrArg List.ofFn
  funext j
  obtain ⟨id,ageEq,edge⟩ := hx.2.2 j
  apply slotInput_eq (y:=labelInput W left right z' j) id _ edge
  change _=(Word.ofNat W (min _ (2^W-1))).value
  rw [fromNat_exact (small _)]
  rwa [cv] at ageEq

set_option maxHeartbeats 2000000 in
theorem executableBPM (g : Engine) (calls : g.Calls) :
    let E := engineEnvelope g exactPrecisionPolynomial
    let D := PriceLayout.deployPolynomials g E.queryWidth E.outputWidth
    ExecutableBPM g calls (exactPreprocessingClock g+D.1+initialQueueClock E.queryWidth E.outputWidth)
      (D.2+feedbackClock E.queryWidth E.outputWidth) := by
  intro E D A _ u v e s d K ch data left right acts rep mat
  have unit (j i) : (data j).model.reward i ≤ 1 := by
    have le := (ch.bounded j i).2
    rw [←rep.reward,(data j).rewards] at le
    exact_mod_cast le
  refine ⟨unit,?_⟩
  intro a tape h pre E' b B W
  obtain ⟨hn,he,parts⟩ := graphInputCovers left right (fun j => (data j).model)
  have hs (j) : s j ≤ h := (parts j).1
  have hd (j) : d j ≤ h := (parts j).2.1
  have fields (j) : (a j).inputBounds h := (parts j).2.2
  obtain ⟨π,keys,preCost,_,pos,sums,each,res⟩ := exactNativePrices s d K ch rep data left right
    g calls tape hn he (fun j => ⟨hs j,hd j⟩) (fun j => (fields j).1) (fun j => (fields j).2.1)
    (fun j => (fields j).2.2.1) (fun j => (fields j).2.2.2) unit
  refine ⟨π,keys,pos,?_⟩
  intro L R q
  have hb : h ≤ b := by simp [b,E',engineEnvelope,pricingEnvelope]; omega
  have bounds (j) : (a j).inputBounds b := (a j).inputBounds_mono (fields j) hb
  have sizes (j) : PriceLayout.outWidth g (s j) (d j) b ≤ B :=
    (envelopeLayout (a j) g exactPrecisionPolynomial h 0 (hs j) (hd j) (Nat.zero_le _)).1
  let rows := fun j => (a j).finalRow g calls (data j) rfl (q j) (add_nonneg (pos _) (pos _))
    (sums j) (bounds j) (sizes j)
  obtain ⟨init,coords,sched,_,reward,_,slot⟩ := deployFinalPrices e h b B s d K a g calls data
    (fun _ => rfl) ch left right acts L R (fun i => pos _) (fun i => pos _) rep mat he hs hd bounds sizes
    (fun i => each _) (fun i => each _) sums
  refine ⟨rows,fun j => ⟨rfl,rfl,(coords j).1,(coords j).2⟩,?_⟩
  intro p tables queue order
  have ds := PriceLayout.deployPolynomials_eval g E.queryWidth E.outputWidth h
  have exactBalance : residualNorm left right p.w (fun i => (L i:ℝ)) (fun i => (R i:ℝ)) = 0 := by
    have same : p.w = fun j => (priceAnswerValue (fun k => (a k).answer g calls) j (q j):ℝ) := by
      funext j
      have nonneg : 0 ≤ q j := add_nonneg (pos _) (pos _)
      simp only [priceAnswerValue,PriceLayout.answer,max_eq_left nonneg]
      rfl
    rw [same]
    exact res
  have high : h < W := by dsimp only [W,PriceLayout.finalWidth]; omega
  have room : 1 < 2^W := Nat.one_lt_two_pow (by omega)
  have budget : (feedbackClock E.queryWidth E.outputWidth).eval h=
      1+h*(28*W+19)+7*W+18+(h+2)*(20*W+12) := by
    simp [feedbackClock,W,PriceLayout.finalWidth,stateWidth,b,B,E',E]
  have queueBuilt := prepareClearingQueue_spec (W:=W) rows left right h he hs
  have queueTime : (initialQueueClock E.queryWidth E.outputWidth).eval h=
      2+h*(3*W+(h+1)*(W+4)+8)+h*(4*W+5) := by
    simp [initialQueueClock,W,PriceLayout.finalWidth,stateWidth,b,B,E',E]
  let played : Schedule p left right := ⟨sched.choose,sched.choose,sched.maximal,sched.serve_good,
    fun _ => Finset.Subset.rfl,fun z => (sched.maximal z).2.1⟩
  let leftPrice := fun i => (L i:ℝ)
  let rightPrice := fun i => (R i:ℝ)
  have rules := rulesFromLP K ch left right rows leftPrice rightPrice rep (fun j => by
    change ((L (left j)+R (right j):ℚ):ℝ)=_; push_cast; rfl)
  have lpos (i) : 0 ≤ leftPrice i := by
    change 0 ≤ (π (i.castAdd v):ℝ); exact_mod_cast pos (i.castAdd v)
  have rpos (i) : 0 ≤ rightPrice i := by
    change 0 ≤ (π (i.natAdd u):ℝ); exact_mod_cast pos (i.natAdd u)
  have factor (es : List (Fin e)) (covers : ∀ j,0<p.w j → j∈es) : RewardFromQueue ch acts p played 3 es := by
    have use := (supplied_schedule_reward_for K ch left right acts rep mat leftPrice rightPrice lpos rpos p rules
      (fun j => (K j).factor_pos) played (fun _ => rfl) es covers).2 0 0 (by norm_num) (by norm_num)
      (by change residualNorm left right p.w _ _ ≤ _; rw [exactBalance]; simp)
    simpa using use
  refine ⟨queueBuilt.1,?_,exactBalance,played,factor (retainedQueue p) (fun j hj => by simpa [retainedQueue] using hj),
    factor order (fun j => (queueBuilt.2.2 j).2),?_,?_⟩
  · simp only [Polynomial.eval_add]
    exact Nat.add_le_add (Nat.add_le_add preCost (init.trans_eq ds.1.symm)) (queueBuilt.2.1.trans_eq queueTime.symm)
  · intro z j x inputs flag fb next
    have w : stateWidth (s j) (rows j).bits ≤ W := by
      change stateWidth (s j) (b+B) ≤ PriceLayout.finalWidth h b B
      apply (show stateWidth (s j) (b+B) ≤ stateWidth h (b+B) by dsimp [stateWidth]; gcongr; exact hs j).trans
      dsimp [PriceLayout.finalWidth]; omega
    have bound : x.val < 2^W := by
      have := x.isLt; have := hs j; have := Nat.lt_two_pow_self (n:=W); omega
    have head := clearHead_spec rows _ (fromNat_exact room) j (inputs j).edge x w bound
    have update := updatedLabels room left right z [j] (x,())
    refine ⟨head.1,head.2.1,update.1,?_⟩
    have a : flag.2.2 ≤ 7*W+18+(h+2)*(20*W+12) := head.2.2.trans (by gcongr; exact hs j)
    have c : next.2 ≤ 1+h*(28*W+19) := update.2.trans (by gcongr)
    rw [Polynomial.eval_add,budget]; omega
  intro z inputs out
  have rooms : h < 2^W := high.trans (Nat.lt_two_pow_self)
  have vu : u ≤ 2^W := by change u+v ≤ h at hn; omega
  have vv : v ≤ 2^W := by change u+v ≤ h at hn; omega
  have valid (j) : (inputs j).id.value=(z.val j).1.val ∧
      (inputs j).age.value=min (age z.val j) (2^W-1) ∧
      (inputs j).edge=(vertexName W (left j),vertexName W (right j)) ∧
      (inputs j).edge.1.length ≤ W ∧ (inputs j).edge.2.length ≤ W := by
    have limit := (z.val j).1.isLt
    have model := hs j
    exact ⟨fromNat_exact (by omega),fromNat_exact (lt_of_le_of_lt (min_le_right _ _)
      (Nat.sub_lt (Nat.two_pow_pos _) (by decide))),rfl,(wordCells_spec _).2.le,(wordCells_spec _).2.le⟩
  have exec := slot z (vertexName W) (vertexName W) (vertexName_injective vu) (vertexName_injective vv)
    inputs valid
  refine ⟨exec.1,?_⟩
  intro obs fb next
  have hx := updatedLabels room left right z.val (sched.choose z).toList obs
  refine ⟨hx.1,?_⟩
  have upd : next.2 ≤ 1+h*(28*W+19) := hx.2.trans (by gcongr)
  rw [Polynomial.eval_add,budget]
  exact Nat.add_le_add (exec.2.trans_eq ds.2.symm) (by omega)

#print axioms executableBPM

theorem bpmFromOptimizer (opt : OAI.Optimization.LinearProgramming.StronglyPolynomialOptimization) :
    NativeBPMStatement := by
  let math := applications opt
  exact ⟨correctedBPMReward,fixedEngine math,fixedEngine_calls math,_,_,executableBPM _ _⟩

end RestlessMatchings.NativeSolver.Binary
