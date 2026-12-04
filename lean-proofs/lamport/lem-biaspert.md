**⟨1⟩1. Change one observation law.**
Replace factors of the selected-edge product law one at a time. Hold the other observations fixed in two consecutive hybrids. Only the substituted edge can change the next label, so Lemma 3 bounds its bias oscillation by $\Lambda$ for either $h_P$ or $h_Q$.

**⟨1⟩2. Sum the kernel error.**
For edge $e$, the power bound of Lemma 2 uses the local maximum row error $\epsilon_e$ and gives predictive TV at most $\Lambda\epsilon_e$. By ⟨1⟩1 its contribution is at most $\Lambda^2\epsilon_e$. Telescoping the hybrids yields $|(K_P^A-K_Q^A)h_R(z)|\le\Lambda^2\sum_{e\in A}\epsilon_e$.

**⟨1⟩3. Q.E.D.**
Add the reward error from Lemma 2. Each $\epsilon_e\le\Delta(P,Q)$ and each matching has at most $H$ edges. Taking the supremum gives $c_\sharp(P,Q)\le H(\Lambda+\Lambda^2)\Delta(P,Q)$.
