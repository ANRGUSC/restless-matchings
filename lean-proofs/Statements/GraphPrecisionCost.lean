import Statements.BPMRuntimeGraphPrice
import Statements.BPMRuntimeMatrix

namespace RestlessMatchings.Planning.BPMRuntime
open CorrectedPricing Matrix

/-- If dimensions and source-field widths are bounded by h, the precision
initializer can write a one followed by this many binary zeros. -/
def uniformPriceBits (h : ℕ) :=
  let rows := h+2
  let columns := (h+1)*h+1
  let field := matrixFieldWidth h h + 1
  let rowBits := 1+(columns+1)*field
  h*(h+1+h*(h+1)*(h+1)+h*rows*(rows+1+rowBits)+(h+2))

def GraphPrecisionCost : Prop :=
  ∀ (n e h : ℕ) (s d : Fin e → ℕ) (m : ∀ j, LocalLP.Input (Fin (s j+1)) (Fin (d j))),
    n ≤ h → e ≤ h → (∀ j, s j ≤ h ∧ d j ≤ h) →
    (∀ j i, (Fraction.ofRat ((m j).reward i)).Fits h) →
    (∀ j i k, (Fraction.ofRat ((m j).weight i k)).Fits h) →
    (∀ j i t, (Fraction.ofRat ((m j).switch i t)).Fits h) →
    (∀ j t, (m j).age t ≤ 2^h) →
    representedPriceBound n e (fun j => (m j).age) (fun j => transitionEntry (m j))
      (fun j => (m j).reward) ≤ 2^uniformPriceBits h

end RestlessMatchings.Planning.BPMRuntime
