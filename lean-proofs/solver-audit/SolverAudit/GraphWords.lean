import SolverAudit.PriceTape
import Proofs.BPMRuntimeWordLP

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.RAM
open Planning Planning.BPMRuntime CorrectedPricing CostedLP

abbrev rowCount (s d : ℕ) := Fintype.card (Option (Fin (s+1) × Fin d))
abbrev colCount (s : ℕ) := Fintype.card (Option (Fin (s+1)))

structure PriceLayout (s d : ℕ) where
  model : LocalLP.Input (Fin (s+1)) (Fin d)
  rows : Option (Fin (s+1) × Fin d) ≃ Fin (rowCount s d)
  cols : Option (Fin (s+1)) ≃ Fin (colCount s)
  age : ∀ t, 1 ≤ model.age t
  reward : ∀ i, model.reward i ≤ 1

namespace PriceLayout

def tape {s d} (a : PriceLayout s d) (q : ℚ) : List ℚ :=
  lpInput ((priceMatrix a.model q).submatrix a.rows.symm a.cols.symm)
    (priceRhs a.model q ∘ a.rows.symm) ++ List.ofFn (minimize none ∘ a.cols.symm)

noncomputable def answer {s d} (a : PriceLayout s d) (g : Engine) (calls : g.Calls)
    (q : ℚ) (hq : 0 ≤ q) : PriceAnswer a.model q where
  x := fun j => readTable 0 (g.result (rowCount s d,colCount s,a.tape q)).1 (a.cols j)
  y := fun i => readTable 0 (g.result (rowCount s d,colCount s,a.tape q)).2 (a.rows i)
  correct := by
    obtain ⟨_,_,_,_,_,cert,_⟩ := (calls.price _ _ a.model q a.age a.reward hq a.rows a.cols).2.1
    exact cert

def inputBounds {s d} (a : PriceLayout s d) (b : ℕ) : Prop :=
  (∀ i, (Fraction.ofRat (a.model.reward i)).Fits b) ∧
  (∀ i j, (Fraction.ofRat (a.model.weight i j)).Fits b) ∧
  (∀ i t, (Fraction.ofRat (a.model.switch i t)).Fits b) ∧ ∀ t, a.model.age t ≤ 2^b

def cells (s d : ℕ) := rowCount s d*colCount s+rowCount s d+colCount s
def tapeBits (s d b : ℕ) := cells s d*(3+2*matrixFieldWidth s b)
def outWidth (g : Engine) (s d b : ℕ) := polyBound g.B g.E (tapeBits s d b)

def dyadicInput {w} (arg : PricePair w) : SignedPair :=
  (false,wordCells arg.1,wordCells arg.2)

theorem dyadicValue {w} (arg : PricePair w) :
    normalizedValue (dyadicInput arg) = prefixValue (prefixNumbers arg) := by
  simp [dyadicInput,normalizedValue,intOfSign,Rat.mkRat_eq_div,prefixValue,prefixNumbers,
    (wordCells_spec arg.1).1,(wordCells_spec arg.2).1]

noncomputable def normCharge {w} (arg : PricePair w) :=
  (normalizeWords.runs (dyadicInput arg)).choose

theorem normCharge_spec {w} (arg : PricePair w) :
    normCharge arg ≤ normalizeWords.bound.eval (8*w+12) ∧
    Runs normalizeWords.program (singletonStore normalizeWords.input (signedPairCode (dyadicInput arg)))
      (singletonStore normalizeWords.output (ratCode (prefixValue (prefixNumbers arg)))) (normCharge arg) := by
  obtain ⟨time,run⟩ := (normalizeWords.runs (dyadicInput arg)).choose_spec
  change Runs normalizeWords.program _ (singletonStore normalizeWords.output
    (ratCode (normalizedValue (dyadicInput arg)))) (normCharge arg) at run
  rw [dyadicValue] at run
  refine ⟨time.trans (Procedure.eval_nat_mono (p:=normalizeWords.bound) ?_),run⟩
  simp [dyadicInput,signedPairCode,prodCode,pairBits_length,Procedure.boolCode,
    (wordCells_spec arg.1).2,(wordCells_spec arg.2).2]
  omega

noncomputable def work {s d w} (a : PriceLayout s d) (g : Engine) (b : ℕ) (arg : PricePair w) :=
  let q := normalizedValue (dyadicInput arg)
  let rows := priceTapeCells b a.model q a.rows a.cols
  normCharge arg+(rows.map Prod.snd).sum +
    rawWordTicks g (w,(a.cols none).val,rowCount s d,colCount s,rows.map Prod.fst)

noncomputable def workBound {s d} (a : PriceLayout s d) (g : Engine) (b w : ℕ) :=
  normalizeWords.bound.eval (8*w+12)+cells s d*assemblyBudget s b+
    (rawWordClock g).eval (w+(a.cols none).val+rowCount s d+colCount s+cells s d*(matrixFieldWidth s b+3)+1)

theorem answerWidths {s d b} (a : PriceLayout s d) (g : Engine) (calls : g.Calls)
    (bounds : a.inputBounds b) (q : ℚ) (hq : 0 ≤ q) (fits : (Fraction.ofRat q).Fits b) :
    ∀ i, ratBits ((a.answer g calls q hq).x i) ≤ outWidth g s d b := by
  intro i
  have actual := (calls.price _ _ _ q a.age a.reward hq a.rows a.cols).2.2.1 i
  obtain ⟨rr,ww,ff,aa⟩ := bounds
  have tapeBound := (nativePricingInputSize a.model q a.rows a.cols fits rr ww ff aa).2
  apply actual.trans
  unfold outWidth polyBound
  gcongr
  exact tapeBound

/-- The graph callback pays the measured native bit run for its actual
dyadic input and assembled tape. Its output stack contains exactly the
two fixed-width coordinates returned to the graph arithmetic. -/
theorem physicalQuery {s d b w} (a : PriceLayout s d) (g : Engine) (calls : g.Calls)
    (bounds : a.inputBounds b) (arg : PricePair w) (hc : (Fraction.ofRat (prefixValue (prefixNumbers arg))).Fits b) :
    let q := prefixValue (prefixNumbers arg)
    let rows := priceTapeCells b a.model q a.rows a.cols
    let req := (w,(a.cols none).val,rowCount s d,colCount s,rows.map Prod.fst)
    let out := positivePair (w:=w) ((a.answer g calls (max q 0) (le_max_right _ _)).x none)
    a.work g b arg ≤ a.workBound g b w ∧
    Runs (rawWordOracle g).program (singletonStore (rawWordOracle g).input (rawWordCode req))
      (singletonStore (rawWordOracle g).output (wordResultCode (wordCells out.1,wordCells out.2))) (rawWordTicks g req) := by
  intro q rows req out
  obtain ⟨rr,ww,ff,aa⟩ := bounds
  obtain ⟨normalized,len,fields,assembly⟩ := priceTapeCells_spec a.model q a.rows a.cols hc rr ww ff aa
  obtain ⟨ticks,run⟩ := rawWordTicks_spec g w (a.cols none).val _ _ _ (rows.map Prod.fst) fields
  have hq : 0 ≤ q := by dsimp [q,prefixValue,prefixNumbers]; positivity
  have eqOut : asWords g (w,(a.cols none).val,rowCount s d,colCount s, (rows.map Prod.fst).map normalizedValue) =
      (wordCells out.1,wordCells out.2) := by
    rw [normalized]
    simp only [out,positivePair,answer,asWords,selected,max_eq_left hq,tape]
  rw [eqOut] at run
  refine ⟨?_,run⟩
  simp only [work,dyadicValue]
  have cost := (normCharge_spec arg).1
  change normCharge arg + (rows.map Prod.snd).sum + rawWordTicks g req ≤ _
  unfold workBound
  apply Nat.add_le_add (Nat.add_le_add cost assembly)
  apply ticks.trans_eq
  congr 1
  change (rows.map Prod.fst).length=cells s d at len
  simp only [encodingSize,len,Nat.add_assoc]

noncomputable def fullWork {s d} (a : PriceLayout s d) (g : Engine) (b : ℕ) (q : ℚ) :=
  let rows := priceTapeCells b a.model q a.rows a.cols
  (rows.map Prod.snd).sum+rawTicks g (rowCount s d,colCount s,rows.map Prod.fst)

noncomputable def fullBound {s d} (_a : PriceLayout s d) (g : Engine) (b : ℕ) :=
  cells s d*assemblyBudget s b+
    (rawClock g).eval (rowCount s d+colCount s+cells s d*(matrixFieldWidth s b+3)+1)

/-- The last LP call returns every primal potential and every dual
coefficient on the machine's output stack for threshold extraction. -/
theorem physicalFinal {s d b} (a : PriceLayout s d) (g : Engine) (bounds : a.inputBounds b)
    (q : ℚ) (hc : (Fraction.ofRat q).Fits b) :
    let rows := priceTapeCells b a.model q a.rows a.cols
    let req := (rowCount s d,colCount s,rows.map Prod.fst)
    a.fullWork g b q ≤ a.fullBound g b ∧
    Runs (rawSolver g).program (singletonStore (rawSolver g).input (rawInputCode req))
      (singletonStore (rawSolver g).output (solutionCode (g.result (rowCount s d,colCount s,a.tape q)))) (rawTicks g req) := by
  intro rows req
  obtain ⟨rr,ww,ff,aa⟩ := bounds
  obtain ⟨normalized,len,fields,assembly⟩ := priceTapeCells_spec a.model q a.rows a.cols hc rr ww ff aa
  obtain ⟨ticks,run⟩ := rawTicks_spec g _ _ _ (rows.map Prod.fst) fields
  rw [show (rows.map Prod.fst).map normalizedValue = a.tape q from normalized] at run
  refine ⟨Nat.add_le_add assembly (ticks.trans_eq ?_),run⟩
  congr 1
  change (rows.map Prod.fst).length=cells s d at len
  simp only [encodingSize,len,Nat.zero_add,Nat.add_assoc]

end PriceLayout

/-- The native word solver needed by the full graph loop. Bounds are numeric
expressions in source dimensions, input width and the fixed engine clocks.
No price oracle or feasibility certificate is supplied by the caller. -/
theorem nativeWordSolver {e b B w cap K : ℕ} (s d : Fin e → ℕ)
    (a : ∀ j, PriceLayout (s j) (d j)) (g : Engine) (calls : g.Calls)
    (grid : Word w) (hg : 0<grid.value) (gd : grid.value ≤ 2^b) (num : 2*cap ≤ 2^b)
    (bounds : ∀ j, (a j).inputBounds b) (bw : B<w)
    (hb : ∀ j, PriceLayout.outWidth g (s j) (d j) b ≤ B)
    (hk : ∀ j, (a j).workBound g b w ≤ K) :
    let solve := fun j => (a j).answer g calls
    WordSolverSpec B cap K grid (edgeAnswerWords solve (fun j => (a j).work g b)) (priceAnswerValue solve) := by
  intro solve
  have fits (y : Word w) (room : y.value ≤ 2*cap) :
      (Fraction.ofRat ((y.value:ℚ)/grid.value)).Fits b := by
    let f : Fraction := ⟨y.value,grid.value⟩
    apply fraction_canonical_fits (x:=f)
    exact ⟨hg,by simpa [f] using room.trans num,gd⟩
  apply edgeAnswerWordSpec solve _ grid (fun j => (a j).age) (fun j => (a j).reward) bw
  · intro j y room
    let q : ℚ := (y.value:ℚ)/grid.value
    have pos : 0 ≤ q := by dsimp [q]; positivity
    let x := ((a j).answer g calls q pos).x none
    have size : ratBits x ≤ B := ((a j).answerWidths g calls (bounds j) q pos (fits y room) none).trans (hb j)
    have power := Nat.lt_pow_succ_log_self (b:=2) (by decide) x.den
    have exponent : x.den.log2+1 ≤ B := by unfold ratBits at size; omega
    have small : x.den ≤ 2^B := (by simpa only [←Nat.log2_eq_log_two] using power.le :
      x.den ≤ 2^(x.den.log2+1)) |>.trans (Nat.pow_le_pow_right Nat.zero_lt_two exponent)
    change (((a j).answer g calls (max q 0) _).x none).den ≤ 2^B
    simpa only [x,PriceLayout.answer,max_eq_left pos] using small
  · intro j y room
    exact ((a j).physicalQuery g calls (bounds j) (y,grid) (fits y room)).1.trans (hk j)

#print axioms nativeWordSolver
end RestlessMatchings.NativeSolver.Binary
