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

set_option maxHeartbeats 2000000 in
theorem executableBPM (g : Engine) (calls : g.Calls) :
    let E := engineEnvelope g exactPrecisionPolynomial
    let D := PriceLayout.deployPolynomials g E.queryWidth E.outputWidth
    ExecutableBPM g calls (exactPreprocessingClock g+D.1) (D.2+feedbackClock E.queryWidth E.outputWidth) := by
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
  intro p tables
  have ds := PriceLayout.deployPolynomials_eval g E.queryWidth E.outputWidth h
  have exactBalance : residualNorm left right p.w (fun i => (L i:ℝ)) (fun i => (R i:ℝ)) = 0 := by
    have same : p.w = fun j => (priceAnswerValue (fun k => (a k).answer g calls) j (q j):ℝ) := by
      funext j
      have nonneg : 0 ≤ q j := add_nonneg (pos _) (pos _)
      simp only [priceAnswerValue,PriceLayout.answer,max_eq_left nonneg]
      rfl
    rw [same]
    exact res
  refine ⟨?_,exactBalance,sched,reward exactBalance,?_⟩
  · rw [Polynomial.eval_add]
    exact Nat.add_le_add preCost (init.trans_eq ds.1.symm)
  intro z inputs out
  have high : h < W := by dsimp only [W,PriceLayout.finalWidth]; omega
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
  let cap := Word.ofNat W (2^W-1)
  have pow : 1 < 2^W := Nat.one_lt_two_pow (by omega)
  have cv : cap.value=2^W-1 := fromNat_exact (by omega)
  have ho : (Word.ofNat W 1).value=1 := fromNat_exact pow
  have hx := refreshSlot (Word.ofNat W 1) cap ho (by omega) z.val (sched.choose z) obs inputs
    (fun _ => rfl) (fun j => by rw [cv]; exact (valid j).2.1)
  refine ⟨hx.1.trans ?_,?_⟩
  · apply congrArg List.ofFn
    funext j
    obtain ⟨id,ageEq,edge⟩ := hx.2.2 j
    apply slotInput_eq (y:=labelInput W left right (after z.val (sched.choose z) obs) j) id _ edge
    change _=(Word.ofNat W (min _ (2^W-1))).value
    rw [fromNat_exact (lt_of_le_of_lt (min_le_right _ _) (show 2^W-1 < 2^W by omega))]
    rwa [cv] at ageEq
  · have budget : (feedbackClock E.queryWidth E.outputWidth).eval h=1+h*(28*W+19) := by
      simp [feedbackClock,W,PriceLayout.finalWidth,stateWidth,b,B,E',E]
    rw [Polynomial.eval_add,budget]
    exact Nat.add_le_add (exec.2.trans_eq ds.2.symm) (hx.2.1.trans (by gcongr))

#print axioms executableBPM
end RestlessMatchings.NativeSolver.Binary
