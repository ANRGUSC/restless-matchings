**⟨1⟩1. Bound disagreement along the observations of each edge.**
Fix two initial labels and a policy for the first. In the second system feed that policy a private virtual history so both systems choose the same actions.

**⟨2⟩1. Construct the paired histories.**
For each selected edge use a maximal coupling of its real and virtual predictions. Sample real observations first, then sample virtual observations conditionally from the product coupling. Each marginal has its prescribed law, so the virtual history has the policy's law by induction.

**⟨2⟩2. Sum disagreements in play order.**
Write $M_{e,k}$ for disagreement on edge $e$ at its $k$th play, and set it to zero if that play never occurs. After agreement the predictions agree. After disagreement, at least one transition contracts their total variation to at most $\rho$. Thus $\mathbb E M_{e,k}\le\rho\mathbb E M_{e,k-1}$ after the first play, and the expected total is at most $\Lambda$.

**⟨1⟩2. Obtain uniform oscillation bounds.**
Actions agree, so reward differences are bounded by the selected-edge disagreements. Sum ⟨1⟩1 over all edges for $E\Lambda$, or only over the initially different coordinate for $\Lambda$. Interchanging labels gives the same bounds on optimal finite-horizon and discounted values.

**⟨1⟩3. Pass to the average-reward equation.**
Center discounted values at $z_0$. By ⟨1⟩2 these relative values are uniformly bounded, and $(1-\gamma)V_\gamma(z_0)\in[0,H]$. Take a diagonal subsequence as $\gamma$ tends to one. Finitely many actions and finitely many successors per action let the limit pass through the Bellman equation. Its bias inherits both oscillation bounds.

**⟨1⟩4. Q.E.D.**
Telescope the limiting optimality inequality from ⟨1⟩3. The endpoint difference costs at most $B_0=E\Lambda$, hence $V^*_{Q,L}(z)\le Lg_Q+B_0$. A maximizing selector attains $g_Q$.
