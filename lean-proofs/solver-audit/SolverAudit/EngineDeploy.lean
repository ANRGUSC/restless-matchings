import SolverAudit.EngineBank
import Proofs.BPMRuntimeDeploy
import Proofs.BPMRuntimeOutput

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

theorem endpointTicks_spec {b} (x y : ℚ)
    (hx : (Fraction.ofRat x).Fits b) (hy : (Fraction.ofRat y).Fits b) :
    endpointTicks x y ≤ Procedure.ratAdd.bound.eval (64*(b+1)+32) ∧
    Runs Procedure.ratAdd.program
      (singletonStore Procedure.ratAdd.input (prodCode ratCode ratCode (x,y)))
      (singletonStore Procedure.ratAdd.output (ratCode (x+y))) (endpointTicks x y) := by
  obtain ⟨time,run⟩ := (Procedure.ratAdd.runs (x,y)).choose_spec
  refine ⟨time.trans (Procedure.eval_nat_mono (p:=Procedure.ratAdd.bound) ?_),run⟩
  have xx := (rationalCode_length x).trans (Nat.mul_le_mul_left 4 (fieldDigits hx))
  have yy := (rationalCode_length y).trans (Nat.mul_le_mul_left 4 (fieldDigits hy))
  simp only [prodCode,pairBits_length]
  omega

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

noncomputable def finalPassBudget (g : Engine) (h b B : ℕ) : ℕ :=
  let R := (h+1)*h+1
  let V := h+2
  let N := R*V+R+V
  let W := finalWidth h b B
  N*assemblyBudget h b+(bankClock g).eval (W+R+V+N*(matrixFieldWidth h b+3)+1)+V*(15*W+6)

def tableBudget (h b B : ℕ) :=
  let W := finalWidth h b B
  1+(h+1)*(stateRowBudget h h W+4*W+7)+3

noncomputable def setupBudget (g : Engine) (h b B : ℕ) :=
  h*(Procedure.ratAdd.bound.eval (64*(b+1)+32)+finalPassBudget g h b B) + 1+h*tableBudget h b B

def slotBudget (h b B : ℕ) :=
  let W := finalWidth h b B
  4+h*(5*W+16+(h+2)*(20*W+12))+h*(13*W+12+(2*W+3)*(2*h))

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

theorem deployPolynomials_eval (g : Engine) (b B : Polynomial ℕ) (h : ℕ) :
    (deployPolynomials g b B).1.eval h= setupBudget g h (b.eval h) (B.eval h) ∧
    (deployPolynomials g b B).2.eval h= slotBudget h (b.eval h) (B.eval h) := by
  simp [deployPolynomials,setupBudget,finalPassBudget,tableBudget,slotBudget,finalWidth,
    stateWidth,stateRowBudget,matrixFieldWidth,assemblyBudget,matrixEntryBudget,wordPrimitiveBudget,Polynomial.eval_comp]

def signedCopyCost (w : ℕ) (q : ℚ) :=
  (copySigned (decide (q.num<0)) (Word.ofNat w q.num.natAbs) (Word.ofNat w q.den)).2

noncomputable def finalPass {s d} (a : PriceLayout s d) (g : Engine) (b B : ℕ) (q : ℚ) : ℕ :=
  let w := stateWidth s (b+B)
  let cells := priceTapeCells b a.model q a.rows a.cols
  let input := (w,0,rowCount s d,colCount s,cells.map Prod.fst)
  let sol := g.result (rowCount s d,colCount s,a.tape q)
  (cells.map Prod.snd).sum+bankTicks g input + ∑ i : Fin (colCount s), signedCopyCost w (readTable 0 sol.1 i)

theorem finalPass_spec {s d h b B} (a : PriceLayout s d) (g : Engine) (calls : g.Calls)
    (q : ℚ) (hq : 0 ≤ q) (hs : s ≤ h) (hd : d ≤ h)
    (fits : (Fraction.ofRat q).Fits b) (bounds : a.inputBounds b) :
    let w := stateWidth s (b+B)
    let input := (w,0,rowCount s d,colCount s,(priceTapeCells b a.model q a.rows a.cols).map Prod.fst)
    let bank := bankOutput g input
    a.finalPass g b B q ≤ finalPassBudget g h b B ∧
    Runs (finalBank g).program (singletonStore (finalBank g).input (rawWordCode input))
      (singletonStore (finalBank g).output (bankCode bank)) (bankTicks g input) ∧
    bank.1=g.result (rowCount s d,colCount s,a.tape q) ∧
    ∀ i, bank.2[(a.cols i).val]? = some (signedRegister w ((a.answer g calls q hq).x i)) := by
  intro w input bank
  let rows := priceTapeCells b a.model q a.rows a.cols
  obtain ⟨norm,len,fields,asm⟩ := priceTapeCells_spec a.model q a.rows a.cols fits bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2
  have normal : (rows.map Prod.fst).map normalizedValue = a.tape q := norm
  let sol := g.result (rowCount s d,colCount s,a.tape q)
  have same : bank = (sol,signedBank (w,colCount s,sol)) := by
    exact congrArg (fun t => let z := g.result (rowCount s d,colCount s,t)
      (z,signedBank (w,colCount s,z))) normal
  obtain ⟨ticks,run⟩ := bankTicks_spec g w (rowCount s d) (colCount s) _ (rows.map Prod.fst) fields
  refine ⟨?_,run,congrArg Prod.fst same,?_⟩
  · have nr : rowCount s d ≤ (h+1)*h+1 := by simp only [rowCount,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]; gcongr
    have nv : colCount s ≤ h+2 := by simp [colCount]; omega
    let N := ((h+1)*h+1)*(h+2)+((h+1)*h+1)+(h+2)
    have nc : cells s d ≤ N := by dsimp only [cells,N]; gcongr
    have field : matrixFieldWidth s b ≤ matrixFieldWidth h b := by unfold matrixFieldWidth; gcongr
    have nw : w ≤ finalWidth h b B := by
      apply (show w ≤ stateWidth h (b+B) by dsimp [w,stateWidth]; gcongr).trans
      dsimp [finalWidth]; omega
    have work : assemblyBudget s b ≤ assemblyBudget h b := by
      dsimp [assemblyBudget,matrixEntryBudget,wordPrimitiveBudget,matrixFieldWidth]
      gcongr
    have copy := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin (colCount s)) _ =>
      (copiedRegister w (readTable 0 sol.1 i)).2)
    change _ ≤ _ at copy
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at copy
    change (rows.map Prod.snd).sum + bankTicks g input + (∑ i : Fin (colCount s), signedCopyCost w (readTable 0 sol.1 i)) ≤ _
    unfold finalPassBudget
    apply Nat.add_le_add (Nat.add_le_add (asm.trans (Nat.mul_le_mul nc work)) (ticks.trans ?_)) (copy.trans ?_)
    · apply Procedure.eval_nat_mono
      change (rows.map Prod.fst).length=cells s d at len
      simp only [encodingSize,len,Nat.add_zero]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add nw nr) nv)
        (Nat.mul_le_mul nc (by omega))) 1
    · exact Nat.mul_le_mul nv (by omega)
  · intro i
    rw [same]
    change (signedBank (w,colCount s,sol))[(a.cols i).val]? = _
    rw [List.getElem?_eq_getElem (by simpa [signedBank] using (a.cols i).isLt),registerAt]
    rfl

end PriceLayout

/-- Construct the final native solver rows and their stored threshold tables
from the vertex prices. The same indexed selector appears in the reward,
the fixed priority-order equation, and the actual per-slot evaluation. -/
theorem deployFinalPrices {U V A : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Nonempty A]
    (e h b B : ℕ) (s d : Fin e → ℕ) (K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j)))
    (a : ∀ j, PriceLayout (s j) (d j)) (g : Engine) (calls : g.Calls)
    (model : ∀ j, RationalEndpoints (K j)) (align : ∀ j,(model j).model=(a j).model)
    (ch : Channels (Fin e) (fun j => Fin (s j+1))) (left : Fin e → U) (right : Fin e → V)
    (acts : A → Finset (Fin e)) (pL : U → ℚ) (pR : V → ℚ)
    (hl : ∀ i, 0 ≤ pL i) (hr : ∀ i, 0 ≤ pR i)
    (rep : Represents K ch) (mat : ∀ i, Matching left right (acts i))
    (he : e ≤ h) (hs : ∀ j, s j ≤ h) (hd : ∀ j, d j ≤ h)
    (bounds : ∀ j,(a j).inputBounds b) (sizes : ∀ j,PriceLayout.outWidth g (s j) (d j) b ≤ B)
    (fitL : ∀ i, (Fraction.ofRat (pL i)).Fits b) (fitR : ∀ i,(Fraction.ofRat (pR i)).Fits b)
    (fits : ∀ j, (Fraction.ofRat (pL (left j)+pR (right j))).Fits b) :
    let q := fun j => pL (left j)+pR (right j)
    let rows := fun j => (a j).finalRow g calls (model j) (align j) (q j)
      (add_nonneg (hl _) (hr _)) (fits j) (bounds j) (sizes j)
    let p := pricesFromLP rows
    let W := PriceLayout.finalWidth h b B
    let tables := storeGraphTables (List.ofFn fun j => savedEdgeTable W (rows j))
    (∑ j, (PriceLayout.endpointTicks (pL (left j)) (pR (right j))+(a j).finalPass g b B (q j))) +
      tables.2 ≤ PriceLayout.setupBudget g h b B ∧
    (∀ j, (rows j).excess=((a j).answer g calls (q j) (add_nonneg (hl _) (hr _))).x none ∧
      (∀ i,(rows j).potential i=((a j).answer g calls (q j) (add_nonneg (hl _) (hr _))).x (some i))) ∧
    ∃ sched : Schedule p left right,
      (∀ z, sched.choose z = greedy left right ((List.finRange e).filter fun j => decide (j ∈ p.eligible z.val))
        (p.good z.val)) ∧
      (residualNorm left right p.w (fun i => (pL i:ℝ)) (fun i => (pR i:ℝ)) = 0 →
        RewardFactor ch acts p sched 3) ∧
      (∀ ε η : ℝ, 0 ≤ ε → η ≤ ε/(4+ε) →
        residualNorm left right p.w (fun i => (pL i:ℝ)) (fun i => (pR i:ℝ)) ≤ η*∑ j, p.w j →
        RewardFactor ch acts p sched (3+ε)) ∧
      ∀ (z : {z // p.Valid left right z}) (l : U → List Bool) (r : V → List Bool),
        Function.Injective l → Function.Injective r →
        ∀ input : Fin e → SlotInput W,
        (∀ j, (input j).id.value=(z.val j).1.val ∧ (input j).age.value=min (age z.val j) (2^W-1) ∧
          (input j).edge=(l (left j),r (right j)) ∧
          (input j).edge.1.length ≤ W ∧ (input j).edge.2.length ≤ W) →
        let out := deploySlot (Word.ofNat W 1) (List.ofFn input) tables.1
        out.1.toFinset=(sched.choose z).image (fun j => (input j).edge) ∧
          out.2 ≤ PriceLayout.slotBudget h b B := by
  intro q rows p W tables
  have bill (j) := ((a j).finalPass_spec (B:=B) g calls (q j) (add_nonneg (hl _) (hr _)) (hs j) (hd j)
    (fits j) (bounds j)).1
  have wide (j) : stateWidth (s j) (rows j).bits ≤ W := by
    change stateWidth (s j) (b+B) ≤ PriceLayout.finalWidth h b B
    apply (show stateWidth (s j) (b+B) ≤ stateWidth h (b+B) by dsimp [stateWidth]; gcongr; exact hs j).trans
    dsimp [PriceLayout.finalWidth]; omega
  obtain ⟨sched,ord,reward,impl⟩ := deploymentWithPriority true e s d K ch left right acts rows
    (fun i => (pL i:ℝ)) (fun i => (pR i:ℝ)) rep mat (fun j => by
      change ((pL (left j)+pR (right j):ℚ):ℝ)=_; push_cast; rfl)
    (fun i => by exact_mod_cast hl i) (fun i => by exact_mod_cast hr i)
  have one : (Word.ofNat W 1).value=1 := fromNat_exact (by
    apply Nat.one_lt_two_pow
    dsimp [W,PriceLayout.finalWidth]; omega)
  obtain ⟨init,slot⟩ := impl W (Word.ofNat W 1) one wide
  have sumBound (f : Fin e → ℕ) (n : ℕ) (hx : ∀ j,f j ≤ n) : ∑ j, f j ≤ h*n := by
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hx j)).trans
    simpa using Nat.mul_le_mul_right n he
  have single (j) : 1+(s j+1)*(stateRowBudget (s j) (d j) (stateWidth (s j) (rows j).bits)+4*W+7)+3 ≤
      PriceLayout.tableBudget h b B := by
    dsimp only [PriceLayout.tableBudget,stateRowBudget,wordPrimitiveBudget]
    gcongr <;> first | exact wide j | exact hs j | exact hd j
  refine ⟨?_,fun j => ⟨rfl,fun _ => rfl⟩,sched,ord,?_,reward,?_⟩
  · have qcost := sumBound _ _ (fun j => Nat.add_le_add (PriceLayout.endpointTicks_spec _ _
        (fitL (left j)) (fitR (right j))).1 (bill j))
    have tcost := sumBound _ _ single
    change tables.2 ≤ _ at init
    unfold PriceLayout.setupBudget
    omega
  · intro residual
    have use := reward 0 0 (by norm_num) (by norm_num) (by rw [residual]; simp)
    simpa using use
  · intro z l r il ir input agree out
    obtain ⟨same,work⟩ := slot z l r il ir input agree
    refine ⟨same,work.trans ?_⟩
    have sums := sumBound (fun j => 5*W+16+(s j+2)*(20*W+12)) (5*W+16+(h+2)*(20*W+12))
      (fun j => by gcongr; exact hs j)
    dsimp only [PriceLayout.slotBudget]
    exact Nat.add_le_add (Nat.add_le_add_left sums 4) (by gcongr)

#print axioms deployFinalPrices
end RestlessMatchings.NativeSolver.Binary
