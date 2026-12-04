**⟨1⟩1. Compare the predictions at one edge.**
Telescope $\mu P_e^d-\mu Q_e^d$ by changing one transition at a time. Each inserted row difference has zero mass, and successive powers of $Q_e$ contract it. Summing the geometric factors costs at most $\Lambda$, giving prediction error at most $\Lambda\Delta(P,Q)$, including the identical predictions at age zero.

**⟨1⟩2. Pass from one edge to a matching.**
Fix a label $z$ and a matching $A$. Apply ⟨1⟩1 to the selected edges in the following two comparisons.

**⟨2⟩1. Reward.**
Sum the expectation discrepancies of the selected bounded rewards. Their sum is at most $|A|\Lambda\Delta(P,Q)$.

**⟨2⟩2. Next label.**
The total variation between the two product observation laws is at most the sum of the individual discrepancies. Applying the deterministic label update can only decrease it.

**⟨1⟩3. Q.E.D.**
⟨1⟩1 gives the transition-power inequality. The reward and next-label comparisons of ⟨1⟩2 give the two matching inequalities for every $z,A$.
