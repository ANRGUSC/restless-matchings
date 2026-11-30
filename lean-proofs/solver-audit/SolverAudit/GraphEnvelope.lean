import SolverAudit.GraphWords
import Statements.PricingEnvelope
import SolverAudit.Statements.GraphEnvelope

namespace RestlessMatchings.NativeSolver.Binary
open Polynomial OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.RAM Planning.BPMRuntime

theorem laneSizeTicks_spec (B : Polynomial ℕ) (h e n : ℕ) (he : e ≤ h) (hn : n ≤ h) :
    let m := sizeLanes B
    let w := (e+4)*(B.eval h+1)+2
    let W := (n+3)*(3*w+1)+3
    laneSizeTicks B h e n ≤ (laneSizeClock B).eval h ∧
      Runs m.program (singletonStore m.input (laneInputCode (h,e,n)))
        (singletonStore m.output (prodCode unaryCode unaryCode (w,W))) (laneSizeTicks B h e n) := by
  obtain ⟨steps,run⟩ := ((sizeLanes B).runs (h,e,n)).choose_spec
  refine ⟨steps.trans ?_,run⟩
  have width : (laneInputCode (h,e,n)).length ≤ 5*h+2 := by
    simp only [laneInputCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
    omega
  simpa [laneSizeClock,Polynomial.eval_comp] using (Procedure.eval_nat_mono (p:=(sizeLanes B).bound) width)

/-- The widths and charges accepted by the physical graph pass follow from the
source size. The register polynomial depends on the unpadded rational matrix,
which avoids using the output width to justify its own size. -/
theorem envelopeLayout {s d} (a : PriceLayout s d) (g : Engine) (precision : Polynomial ℕ)
    (h w : ℕ) (hs : s ≤ h) (hd : d ≤ h) (hw : w ≤ ((engineEnvelope g precision).lane).eval h) :
    let E := engineEnvelope g precision
    let b := E.queryWidth.eval h
    PriceLayout.outWidth g s d b ≤ E.outputWidth.eval h ∧
      a.workBound g b w ≤ E.queryWork.eval h ∧ a.fullBound g b ≤ E.fullWork.eval h := by
  intro E b
  let R := (h+1)*h+1
  let V := h+2
  let cells := R*V+R+V
  let f := matrixFieldWidth h b
  let bits := cells*(3+2*f)
  let lane := E.lane.eval h
  have nr : rowCount s d ≤ R := by
    simp only [rowCount,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,R]
    gcongr
  have nv : colCount s ≤ V := by simp [colCount,V]; omega
  have nc : PriceLayout.cells s d ≤ cells := by
    dsimp only [PriceLayout.cells,cells]; gcongr
  have nf : matrixFieldWidth s b ≤ f := by dsimp [f,matrixFieldWidth]; gcongr
  have nb : PriceLayout.tapeBits s d b ≤ bits := by
    dsimp only [PriceLayout.tapeBits,bits]; gcongr
  have power : polyBound g.B g.E (PriceLayout.tapeBits s d b) ≤ polyBound g.B g.E bits := by
    unfold polyBound; gcongr
  have ob : E.outputWidth.eval h = b+polyBound g.B g.E bits+2 := by
    simp [E,b,engineEnvelope,pricingEnvelope,bits,cells,R,V,f,matrixFieldWidth,polyBound]
  have cost : E.queryWork.eval h = normalizeWords.bound.eval (8*lane+12)+cells*assemblyBudget h b+
      (rawWordClock g).eval (lane+V+R+V+cells*(f+3)+1) := by
    simp [E,b,lane,engineEnvelope,pricingEnvelope,cells,R,V,f,assemblyBudget,matrixEntryBudget,
      matrixFieldWidth,wordPrimitiveBudget]
  have final : E.fullWork.eval h = normalizeWords.bound.eval (8*lane+12)+cells*assemblyBudget h b+
      (rawClock g).eval (lane+V+R+V+cells*(f+3)+1) := by
    simp [E,b,lane,engineEnvelope,pricingEnvelope,cells,R,V,f,assemblyBudget,matrixEntryBudget,
      matrixFieldWidth,wordPrimitiveBudget]
  refine ⟨power.trans (by rw [ob]; omega),?_,?_⟩
  all_goals
    have assembly : assemblyBudget s b ≤ assemblyBudget h b := by
      dsimp [assemblyBudget,matrixEntryBudget,wordPrimitiveBudget,matrixFieldWidth]
      gcongr
  · have index : (a.cols none).val ≤ V := (a.cols none).isLt.le.trans nv
    rw [cost]
    unfold PriceLayout.workBound
    apply Nat.add_le_add
    · apply Nat.add_le_add
      · exact Procedure.eval_nat_mono (p:=normalizeWords.bound) (by change _ ≤ 8*lane+12; gcongr)
      · exact Nat.mul_le_mul nc assembly
    · apply Procedure.eval_nat_mono
      gcongr
  · rw [final]
    unfold PriceLayout.fullBound
    apply Nat.add_le_add
    · exact (Nat.mul_le_mul nc assembly).trans (Nat.le_add_left _ _)
    · apply Procedure.eval_nat_mono
      have dim : rowCount s d+colCount s ≤ lane+V+R+V := by omega
      gcongr

#print axioms envelopeLayout
end RestlessMatchings.NativeSolver.Binary
