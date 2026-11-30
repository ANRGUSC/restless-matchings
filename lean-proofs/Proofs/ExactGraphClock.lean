import Proofs.PhysicalExactGraph
import Proofs.PriceLoopSetup

namespace RestlessMatchings.Planning.BPMRuntime
open Polynomial CorrectedPricing

noncomputable def decodingPolynomial (lane : Polynomial ℕ) : Polynomial ℕ :=
  let W := 4*(lane+(X+4)^9)+4
  let fuel := 2*W+1
  let core := 2*W+1+W*(20*W+4)+(13*W+2)
  let stage := 2*W+2+W*(23*W+7)+(3*W+1)+6+fuel*(2*W+1+W*(20*W+4)+(10*W+1)+4)
  (3*W+1)+(1+X*(3*W+3))+(1+X*(6+2*core+fuel*(stage+10*core+6)+2*W))+3*W+4

theorem decoderBound {h n w : ℕ} (lane : Polynomial ℕ) (hn : n ≤ h) (hw : w ≤ lane.eval h) :
    graphDecodeBudget n w ((h+4)^9) ≤ (decodingPolynomial lane).eval h := by
  have equal : (decodingPolynomial lane).eval h = graphDecodeBudget h (lane.eval h) ((h+4)^9) := by
    simp [decodingPolynomial,graphDecodeBudget,prefixStageCost]
  rw [equal]
  unfold graphDecodeBudget prefixStageCost
  dsimp only
  gcongr

end RestlessMatchings.Planning.BPMRuntime
