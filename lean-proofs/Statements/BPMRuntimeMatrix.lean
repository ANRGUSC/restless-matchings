import Statements.BPMRuntimeOutput
import Statements.BPMRuntimeSlack

namespace RestlessMatchings.Planning.BPMRuntime
open scoped BigOperators

/-- A column of the augmented edge LP table. The final column holds
the right-hand side, so all entries sent to the solver share a format. -/
inductive LPColumn (s : ℕ)
  | price
  | state (j : Fin (s+1))
  | rhs

def localEntry {s d : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c : ℚ)
    (i : Option (Fin (s+1) × Fin d)) : LPColumn s → ℚ
  | .price => CostedLP.priceMatrix m c i none
  | .state j => CostedLP.priceMatrix m c i (some j)
  | .rhs => CostedLP.priceRhs m c i

def integerEntry {s d : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c : ℚ) :
    Option (Fin (s+1) × Fin d) → LPColumn s → Fraction
  | none,.price => Fraction.ofRat (-1)
  | none,_ => Fraction.ofNat 0
  | some (_,t),.price => ⟨-(m.age t:ℤ),1⟩
  | some (i,_),.rhs => (Fraction.ofRat c).sub (Fraction.ofRat (m.reward i))
  | some (i,t),.state j =>
    let total := if j=i then accumulate (List.ofFn fun k => Fraction.ofRat (m.weight i k)) else Fraction.ofNat 0
    (Fraction.ofRat (m.switch i t)).mul ((Fraction.ofRat (m.weight i j)).sub total)

def matrixFieldWidth (s b : ℕ) := (s+1)*(b+1)+2*b+1

/-- Exact values and polynomial binary sizes for all the *actual*
entries of the augmented solver matrix. Bounds hold both before and
after reducing each signed rational to canonical form. -/
def LocalMatrixEncoding : Prop :=
  ∀ (s d b : ℕ) (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c : ℚ),
    (Fraction.ofRat c).Fits b → (∀ i, (Fraction.ofRat (m.reward i)).Fits b) →
    (∀ i j, (Fraction.ofRat (m.weight i j)).Fits b) →
    (∀ i t, (Fraction.ofRat (m.switch i t)).Fits b) → (∀ t, m.age t ≤ 2^b) →
    ∀ row col, let raw := integerEntry m c row col
      raw.value = localEntry m c row col ∧ raw.Fits (matrixFieldWidth s b) ∧
      (Fraction.ofRat (localEntry m c row col)).Fits (matrixFieldWidth s b)

end RestlessMatchings.Planning.BPMRuntime
