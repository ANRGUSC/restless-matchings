import Statements.RedrawRuntimeAudit
import Proofs.RedrawRuntimeKernel
import Proofs.RedrawRuntimeRows
import Proofs.RedrawRuntimePolicy

namespace RestlessMatchings.RedrawRuntime
open RedrawFit RedrawRegret

theorem certifiedFitCoordinates : CertifiedFitCoordinates := by
  intro S _ _ _ data ρ p₀ x dual optimal
  let out : CertifiedFitVector data ρ p₀ := ⟨x,dual,optimal⟩
  exact ⟨out.fit.regular,out.nearest⟩

theorem learnerRuntimeComponents : LearnerRuntimeComponents :=
  ⟨cutoffAndEmpiricalEncoding,⟨Binary.learnerCutoff,Binary.learnerCutoffRuntime⟩,
    Binary.empiricalRowRuntime,Binary.fittedKernelRuntime,certifiedFitCoordinates,
    correctedImplementedReward⟩

#print axioms learnerRuntimeComponents
end RestlessMatchings.RedrawRuntime
