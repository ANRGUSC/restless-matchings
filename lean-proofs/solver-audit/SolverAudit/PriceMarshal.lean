import SolverAudit.SignedWords
import SolverAudit.PolicyWords
import Proofs.BPMRuntimeMarshal

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open Planning Planning.BPMRuntime

theorem wordCells_spec {w} (x : Word w) :
    binaryValue (wordCells x) = x.value ∧ (wordCells x).length = w := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih => simp [wordCells,Word.value,binaryValue,ih.1,ih.2]

def matrixSignedInput {s d} (b : ℕ) (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c : ℚ)
    (r : Option (Fin (s+1) × Fin d)) (j : LPColumn s) : SignedPair × ℕ :=
  let B := matrixFieldWidth s b
  let w := B+2
  let (frac,math) := matrixWord b m c r j
  let (sign,convert) := signedParts (Word.ofNat w (2^(B+1))) frac
  ((sign.1,wordCells sign.2.1,wordCells sign.2.2),math+convert+4*w+5)

/-- Compute the coefficient on fixed-width words, then execute the signed
binary gcd routine on the bits actually returned by that word computation.
The final stack contains the exact canonical scalar used in lpInput. -/
theorem matrixWordNormalized {s d b : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c : ℚ)
    (hc : (Fraction.ofRat c).Fits b) (hr : ∀ i, (Fraction.ofRat (m.reward i)).Fits b)
    (hw : ∀ i j, (Fraction.ofRat (m.weight i j)).Fits b)
    (hf : ∀ i t, (Fraction.ofRat (m.switch i t)).Fits b) (ha : ∀ t, m.age t ≤ 2^b)
    (r : Option (Fin (s+1) × Fin d)) (j : LPColumn s) :
    let request := matrixSignedInput b m c r j
    let w := matrixFieldWidth s b+2
    normalizedValue request.1 = localEntry m c r j ∧
    ∃ ticks,
      request.2+ticks ≤ matrixEntryBudget s w + 32*w+14 + normalizeWords.bound.eval (8*w+12) ∧
      Runs normalizeWords.program (singletonStore normalizeWords.input (signedPairCode request.1))
        (singletonStore normalizeWords.output (ratCode (localEntry m c r j))) ticks := by
  intro req w
  obtain ⟨val,fits,_,mod,math⟩ := localMatrixBitCost s d b m c hc hr hw hf ha r j
  let raw := integerEntry m c r j
  let a := (matrixWord b m c r j).1
  let sign := signedParts (Word.ofNat w (2^(matrixFieldWidth s b+1))) a
  obtain ⟨num,den,cost⟩ := signedParts_correct a raw mod fits
  have nbits := wordCells_spec sign.1.2.1
  have dbits := wordCells_spec sign.1.2.2
  have correct : normalizedValue req.1 = localEntry m c r j := by
    change mkRat (intOfSign (sign.1.1,binaryValue (wordCells sign.1.2.1)))
      (binaryValue (wordCells sign.1.2.2)) = _
    rw [nbits.1,dbits.1]
    change mkRat (signedInteger sign.1) sign.1.2.2.value = _
    rw [show signedInteger sign.1 = raw.numerator from num,show sign.1.2.2.value = raw.denominator from den,
      Rat.mkRat_eq_div]
    exact val
  obtain ⟨ticks,time,run⟩ := normalizeWords_bound req.1 w nbits.2.le dbits.2.le
  refine ⟨correct,ticks,?_,correct ▸ run⟩
  change (matrixWord b m c r j).2+sign.2+4*w+5+ticks ≤ _
  change (matrixWord b m c r j).2 ≤ matrixEntryBudget s w at math
  change sign.2 ≤ 28*w+9 at cost
  omega

#print axioms matrixWordNormalized
end RestlessMatchings.NativeSolver.Binary
