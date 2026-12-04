**⟨1⟩1. Transfer the stationary policy's Poisson equation.**
The policy's scalar gain under $Q$ is at least $g_Q-\varepsilon_{\rm plan}$. Replacing $Q$ with $P$ changes its expected one-slot reward by at most $H\Lambda\Delta(P,Q)$.

**⟨2⟩1. Account for the continuation bias.**
Substitute one selected observation law at a time. Lemma 2 bounds each predictive TV discrepancy by $\Lambda\Delta(P,Q)$. The single-edge oscillation of $u_Q$ is at most $b$, and there are at most $H$ substitutions. The expected next-bias error is therefore at most $Hb\Lambda\Delta(P,Q)$ per slot.

**⟨1⟩2. Compare with the true optimal gain over the block.**
Telescope ⟨1⟩1 for $L$ slots. The endpoint cost is at most $B_0$ and the fitted planning shortfall costs $L\varepsilon_{\rm plan}$. The gain comparison of Lemma 5 adds $LH\Lambda(1+\Lambda)\Delta(P,Q)$.

**⟨1⟩3. Q.E.D.**
Adding the two perturbations gives a shortfall from $Lg_P$ of at most $B_0+L\varepsilon_{\rm plan}+LH\Lambda(2+\Lambda+b)\Delta(P,Q)$. Global span permits $b=B_0$. When $b\le\Lambda$, the perturbation coefficient is at most $2H\Lambda(1+\Lambda)$.
