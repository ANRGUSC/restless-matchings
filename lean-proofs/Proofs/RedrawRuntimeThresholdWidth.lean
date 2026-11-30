import Proofs.BPMRuntimeOutput

namespace RestlessMatchings.Planning.BPMRuntime

/-- Lane widths may differ between a statistical plan and its native
table. Both extract the least tight candidate from the same optimal LP
point, including ties. -/
theorem threshold_same_output {s d K} (a b : @SolvedEdge s d K)
    (price : a.c=b.c) (weight : a.excess=b.excess) (pot : a.potential=b.potential) (i : Fin (s+1)) :
    a.time i=b.time i := by
  by_cases pos : 0 < a.excess
  · have pos' : 0 < b.excess := weight ▸ pos
    have extract (x : SolvedEdge K) (hx : 0 < x.excess) :=
      (retainedEdgeExtraction s d x.bits K x.model x.c x.excess x.potential x.age
        x.rewards x.factors x.weights hx x.optimal x.feasible x.cBits x.excessBits
        x.rewardBits x.weightBits x.potentialBits x.endpointBits).2.2.2 i
    obtain ⟨t,ta,zero,minA,_,_⟩ := extract a pos
    obtain ⟨u,ub,eqn,minB,_,_⟩ := extract b pos'
    rw [price,weight,pot] at zero minA
    have same := le_antisymm (minA u eqn) (minB t zero)
    simpa only [SolvedEdge.time,if_pos pos,if_pos pos',ta,ub,Option.getD_some] using same
  · have neg : ¬0<b.excess := weight ▸ pos
    simp only [SolvedEdge.time,if_neg pos,if_neg neg]

#print axioms threshold_same_output
end RestlessMatchings.Planning.BPMRuntime
