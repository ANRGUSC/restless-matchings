import SolverAudit.Statements.PriceTape
import Statements.BPMRuntimeWordLP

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

noncomputable def normCharge {w} (arg : PricePair w) :=
  (normalizeWords.runs (dyadicInput arg)).choose

noncomputable def work {s d w} (a : PriceLayout s d) (g : Engine) (b : ℕ) (arg : PricePair w) :=
  let q := normalizedValue (dyadicInput arg)
  let rows := priceTapeCells b a.model q a.rows a.cols
  normCharge arg+(rows.map Prod.snd).sum +
    rawWordTicks g (w,(a.cols none).val,rowCount s d,colCount s,rows.map Prod.fst)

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

end PriceLayout

end RestlessMatchings.NativeSolver.Binary
