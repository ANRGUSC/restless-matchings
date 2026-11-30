import Statements.BPMRuntimeMatrix
import Statements.BPMRuntimeExtraction

namespace RestlessMatchings.Planning.BPMRuntime

/-- Unreduced binary row sum. The inputs can have unrelated rational
denominators; no division is used. -/
def wordFieldSum {w : ℕ} (zero : EncodedFraction w) :
    List (EncodedFraction w) → EncodedFraction w × ℕ
  | [] => (zero,1)
  | a::xs =>
    let (rest,charge) := wordFieldSum zero xs
    let (sum,math) := a.combine false rest
    (sum,charge+math+2)

def matrixWord {s d : ℕ} (b : ℕ) (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c : ℚ) :
    Option (Fin (s+1) × Fin d) → LPColumn s → EncodedFraction (matrixFieldWidth s b+2) × ℕ :=
  let enc := encodeFraction (matrixFieldWidth s b+2)
  let rat := fun x => enc (Fraction.ofRat x)
  let zero := enc (Fraction.ofNat 0)
  fun row col =>
    match row,col with
    | none,.price => (rat (-1),1)
    | none,_ => (zero,1)
    | some (_,t),.price => zero.combine true (enc (Fraction.ofNat (m.age t)))
    | some (i,_),.rhs => (rat c).combine true (rat (m.reward i))
    | some (i,t),.state j =>
      let (total,scan) := if j=i then wordFieldSum zero (List.ofFn fun k => rat (m.weight i k)) else (zero,1)
      let (diff,math₁) := (rat (m.weight i j)).combine true total
      let (out,math₂) := (rat (m.switch i t)).product diff
      (out,scan+math₁+math₂+2)

def matrixEntryBudget (s w : ℕ) :=
  3+(s+1)*(4*wordPrimitiveBudget w+2)+6*wordPrimitiveBudget w

/-- Binary circuit for each coefficient in the augmented LP matrix. The
word pair encodes an exact unreduced fraction and the individual canonical
numerator and denominator obey the same polynomial width bound. -/
def LocalMatrixBitCost : Prop :=
  ∀ (s d b : ℕ) (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c : ℚ),
    (Fraction.ofRat c).Fits b → (∀ i, (Fraction.ofRat (m.reward i)).Fits b) →
    (∀ i j, (Fraction.ofRat (m.weight i j)).Fits b) →
    (∀ i t, (Fraction.ofRat (m.switch i t)).Fits b) → (∀ t, m.age t ≤ 2^b) →
    ∀ row col, let B := matrixFieldWidth s b
      let raw := integerEntry m c row col
      let out := matrixWord b m c row col
      raw.value = localEntry m c row col ∧ raw.Fits B ∧
        (Fraction.ofRat (localEntry m c row col)).Fits B ∧
        out.1.Encodes raw ∧ out.2 ≤ matrixEntryBudget s (B+2)

end RestlessMatchings.Planning.BPMRuntime
