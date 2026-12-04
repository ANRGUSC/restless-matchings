**⟨1⟩1. Evaluate the fitted selector under truth.**
For the maximizing action of $Q$, its average-reward optimality equation is an equality. Replacing its reward and expected next bias by their $P$ values loses at most $c_\sharp(P,Q)$ per round. Telescope $h_Q$ over $L$ rounds. Its endpoint cost is at most $B_0$, so the deployed reward is at least $Lg_Q-Lc_\sharp-B_0$ in expectation.

**⟨1⟩2. Compare the optimal gains in the other direction.**
Evaluate the $P$-optimal action under $Q$ using the $P$ bias. The same one-step bound yields $g_Q\ge g_P-c_\sharp$.

**⟨1⟩3. Q.E.D.**
Substitute ⟨1⟩2 into ⟨1⟩1. The shortfall from $Lg_P$ is at most $2Lc_\sharp(P,Q)+B_0$. One copy of the perturbation compares gains and one pays for deployment. The manuscript also notes that optimism gives the same order with a doubled radius.
