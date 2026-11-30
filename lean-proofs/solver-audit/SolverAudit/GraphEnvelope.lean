import SolverAudit.GraphWords
import Statements.PricingEnvelope

namespace RestlessMatchings.NativeSolver.Binary
open Polynomial OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.RAM Planning.BPMRuntime

noncomputable def engineEnvelope (g : Engine) (precision : Polynomial ℕ) : PricingEnvelope :=
  pricingEnvelope precision (C g.B*(X+1)^g.E) normalizeWords.bound (rawWordClock g) (rawClock g)

abbrev LaneInput := ℕ × ℕ × ℕ
def laneInputCode : LaneInput → List Bool := prodCode unaryCode (prodCode unaryCode unaryCode)
def laneSizes (B : Polynomial ℕ) (x : LaneInput) : ℕ × ℕ :=
  let w := (x.2.1+4)*(B.eval x.1+1)+2
  (w,(x.2.2+3)*(3*w+1)+3)

/-- Compile the fixed polynomial and evaluate both dynamic lane widths on
    the three source counters (field bound, edge count, vertex count). -/
noncomputable def sizeLanes (B : Polynomial ℕ) :
    P laneInputCode (prodCode unaryCode unaryCode) (laneSizes B) := by
  let field := Procedure.first unaryCode (prodCode unaryCode unaryCode)
  let counts := Procedure.second unaryCode (prodCode unaryCode unaryCode)
  let edges := (Procedure.first unaryCode unaryCode).comp counts
  let vertices := (Procedure.second unaryCode unaryCode).comp counts
  let k := fun n => Procedure.constant laneInputCode unaryCode n
  let b := (evalUnaryPolynomial B).comp field
  let w := Procedure.unaryAdd.comp ((Procedure.unaryMul.comp
    ((Procedure.unaryAdd.comp (edges.pair (k 4))).pair
     (Procedure.unaryAdd.comp (b.pair (k 1))))).pair (k 2))
  let wide := Procedure.unaryAdd.comp ((Procedure.unaryMul.comp
    ((Procedure.unaryAdd.comp (vertices.pair (k 3))).pair
     (Procedure.unaryAdd.comp ((Procedure.unaryMul.comp ((k 3).pair w)).pair (k 1))))).pair (k 3))
  exact w.pair wide

noncomputable def laneSizeClock (B : Polynomial ℕ) :=
  (sizeLanes B).bound.comp (Polynomial.C 5*Polynomial.X+2)
noncomputable def laneSizeTicks (B : Polynomial ℕ) (h e n : ℕ) :=
  ((sizeLanes B).runs (h,e,n)).choose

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
