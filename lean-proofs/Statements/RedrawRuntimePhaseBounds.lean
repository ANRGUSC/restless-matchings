import Statements.RedrawRuntimeEnvelope
import Statements.RedrawRuntimeAssignments
import Statements.RedrawRuntimeCounters
import Statements.RedrawRuntimeFitWords
import Statements.RedrawRuntimeCover

namespace RestlessMatchings.RedrawRuntime
open MainRegret RedrawFit RedrawRegret Estimation Polynomial

noncomputable def initPhasePolynomial : Polynomial ℕ :=
  let x : Polynomial ℕ := X
  let w := x+1
  let d := 1+x*x
  let cutoff := 3+x*(w+2*x+3)+d*(5+(2*x+3)*(w+2*x+2*x*(d+1)+4))
  let cover := 200*(10*(x+w+2)+1)^3
  let raw := 1+x*(3+x*(w+x+3)+(w+x)+(1+x*(2*(w+x+1)+3))+x+2)
  cutoff+cover+x*x*raw

def copiedFitsCost {m n q : ℕ} (s : Edge m n → ℕ) (hist : Data (fun e => Fin (s e+1)) q) :=
  ∑ e, (Binary.emitMatrix (s e+1).bits (List.ofFn fun i => List.ofFn (observedCounts hist e i))).2

def LearnerPhaseBounds : Prop :=
  ∀ run : Binary.CutoffProgram, Binary.LearnerCutoffRuntime run →
    ∀ m n S R T (ρ p₀ : ℚ), 0 < n → 0 ≤ ρ → ρ < 1 → 0 < T →
    let x := learnerInputSize m n S R T ρ p₀
    let cover := Binary.coverWords n.bits T.bits
    let q := (executableCover n T).1
    let D := (executableCutoff ρ.num.natAbs ρ.den T).1
    ∃ (proper : Binary.value ρ.num.natAbs.bits < Binary.value ρ.den.bits) (live : 0 < Binary.value T.bits),
    let cutoff := run ρ.num.natAbs.bits ρ.den.bits T.bits proper live
    Binary.value cover.1=q ∧ cutoff.1=D ∧
    ∀ (s : Edge m n → ℕ), (∀ e, s e+1 ≤ S) → ∀ hist : Data (fun e => Fin (s e+1)) q,
      cover.2+cutoff.2+copiedFitsCost s hist ≤ initPhasePolynomial.eval x

end RestlessMatchings.RedrawRuntime
