import Statements.InitializedGraphPrice
import Proofs.GraphPrecisionCost
import Proofs.GraphPrecisionInit
import Proofs.BPMRuntimeGraphPrice

namespace RestlessMatchings.Planning.BPMRuntime

set_option maxHeartbeats 1600000 in
theorem initializedGraphPrice : InitializedGraphPrice := by
  intro n e s d K ch data M solve represents entries columns tape h hn he dims reward weight switch age
  let model := fun j => (data j).model
  have cap := graphPrecisionCost n e h s d model hn he dims reward weight switch age
  have spec := graphPrecisionInit tape
  change _ = _ ∧ RedrawRuntime.Binary.value (precisionInit tape).2.1 =
    4*(RedrawRuntime.Binary.value (precisionInit tape).1)^2 ∧
    2^uniformPriceBits h ≤ RedrawRuntime.Binary.value (precisionInit tape).1 ∧
    (precisionInit tape).2.2 ≤ 100*((h+4)^9+1) at spec
  obtain ⟨_,hu,hJ,charge⟩ := spec
  obtain ⟨p,first,second,_⟩ := graphPriceWithBound n e s d K ch data M solve represents entries columns
    (RedrawRuntime.Binary.value (precisionInit tape).1) (cap.trans hJ)
  exact ⟨first.trans second.symm,hu,charge⟩

#print axioms initializedGraphPrice
end RestlessMatchings.Planning.BPMRuntime
