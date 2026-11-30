import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import SolverAudit.Statements.EngineBank
import Statements.BPMRuntimeDeploy
import Statements.Implementation.BPMRuntimeOutput

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.RAM
open Planning Planning.BPMRuntime Planning.BPM
open scoped BigOperators

private theorem fitDigits {x : ℚ} {b : ℕ} (bound : ratBits x ≤ b) : (Fraction.ofRat x).Fits b := by
  have cap (k : ℕ) (h : k.log2+1 ≤ b) : k ≤ 2^b := by
    apply (show k ≤ 2^(k.log2+1) by
      simpa only [Nat.log2_eq_log_two] using (Nat.lt_pow_succ_log_self (b:=2) (by decide) k).le).trans
    exact Nat.pow_le_pow_right Nat.zero_lt_two h
  unfold ratBits at bound
  exact ⟨x.den_pos,cap x.num.natAbs (by omega),cap x.den (by omega)⟩

private theorem moreBits {x : Fraction} {b B : ℕ} (h : x.Fits b) (le : b ≤ B) : x.Fits B :=
  ⟨h.1,h.2.1.trans (Nat.pow_le_pow_right Nat.zero_lt_two le),
    h.2.2.trans (Nat.pow_le_pow_right Nat.zero_lt_two le)⟩

namespace PriceLayout

noncomputable def endpointTicks (x y : ℚ) := (Procedure.ratAdd.runs (x,y)).choose

/-- The final LP uses the same fixed engine and numbered register bank as
the iterations. Field widths are chosen before solving. -/
noncomputable def finalRow {s d b B} (a : PriceLayout s d) (g : Engine) (calls : g.Calls)
    {K : ThresholdData (Fin (s+1)) (Fin d)} (model : RationalEndpoints K) (align : model.model=a.model)
    (q : ℚ) (hq : 0 ≤ q) (fits : (Fraction.ofRat q).Fits b) (bounds : a.inputBounds b)
    (size : outWidth g s d b ≤ B) : SolvedEdge K := by
  let sol := a.answer g calls q hq
  have age : K.age=a.model.age := align ▸ model.age
  have re (i) : K.reward i=(a.model.reward i:ℝ) := align ▸ model.rewards i
  have sw (i t) : K.factor i (K.age t)=(a.model.switch i t:ℝ) := align ▸ model.factors i t
  have wt (i j) : K.weight i j=(a.model.weight i j:ℝ) := align ▸ model.weights i j
  let base := solvedEdgeOfOutput K a.model q sol.x sol.y age re sw wt sol.correct
  have output (j) : (Fraction.ofRat (sol.x j)).Fits (b+B) :=
    moreBits (fitDigits ((a.answerWidths g calls bounds q hq fits j).trans size)) (by omega)
  refine ⟨a.model,q,sol.x none,fun i => sol.x (some i),b+B,age,re,sw,wt,
    base.optimal,base.feasible,moreBits fits (by omega),output none,?_,?_,fun i => output (some i),?_⟩
  · exact fun i => moreBits (bounds.1 i) (by omega)
  · exact fun i j => moreBits (bounds.2.1 i j) (by omega)
  · exact fun i t => ⟨moreBits (bounds.2.2.1 i t) (by omega),
      (bounds.2.2.2 t).trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))⟩

def finalWidth (h b B : ℕ) := stateWidth h (b+B)+h+2

/-- Explicit univariate preprocessing and slot polynomials whenever the
source and output widths have already been bounded by polynomials. -/
noncomputable def deployPolynomials (g : Engine) (b B : Polynomial ℕ) : Polynomial ℕ × Polynomial ℕ :=
  let h := Polynomial.X
  let W := (h+1)*(3*(b+B)+2)+5*(b+B)+4+h+2
  let R := (h+1)*h+1
  let V := h+2
  let N := R*V+R+V
  let F := (h+1)*(b+1)+2*b+1
  let ops := fun x : Polynomial ℕ => 2*x+1+x*(20*x+4)+13*x+2
  let assembly := (3+(h+1)*(4*ops (F+2)+2)+6*ops (F+2)) +32*(F+2)+20
  let bank := N*assembly+(bankClock g).comp (W+R+V+N*(F+3)+1)+V*(15*W+6)
  let row := 12+2*(h+1)*(10*ops W+1)+2*ops W+h*(17*ops W+14*W+9)+W
  let table := 1+(h+1)*(row+4*W+7)+3
  (h*(Procedure.ratAdd.bound.comp (64*(b+1)+32)+bank)+1+h*table,
     4+h*(5*W+16+(h+2)*(20*W+12))+h*(13*W+12+(2*W+3)*(2*h)))

def signedCopyCost (w : ℕ) (q : ℚ) :=
  (copySigned (decide (q.num<0)) (Word.ofNat w q.num.natAbs) (Word.ofNat w q.den)).2

noncomputable def finalPass {s d} (a : PriceLayout s d) (g : Engine) (b B : ℕ) (q : ℚ) : ℕ :=
  let w := stateWidth s (b+B)
  let cells := priceTapeCells b a.model q a.rows a.cols
  let input := (w,0,rowCount s d,colCount s,cells.map Prod.fst)
  let sol := g.result (rowCount s d,colCount s,a.tape q)
  (cells.map Prod.snd).sum+bankTicks g input + ∑ i : Fin (colCount s), signedCopyCost w (readTable 0 sol.1 i)

end PriceLayout

end RestlessMatchings.NativeSolver.Binary
