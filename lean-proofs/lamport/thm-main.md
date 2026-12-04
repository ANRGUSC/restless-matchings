**⟨1⟩1. Split the horizon at the end of exploration.**
The cover takes $\tau=C(q+1)$ rounds and costs at most $H\tau$. Let $L=T-\tau$.

**⟨1⟩2. Bound the shortfall on a successful fit.**
Use the confidence event of Lemma 1, so the maximum row error is at most $\beta(q,\delta)$.

**⟨2⟩1. Bound exploitation from below.**
Lemmas 4 and 5 give expected remaining learner reward at least $Lg_P-2LH(\Lambda+\Lambda^2)\beta(q,\delta)-B_0$ from the post-cover label.

**⟨2⟩2. Bound the oracle from above.**
Lemma 3 gives $V^*_{P,T}(z_1)\le Tg_P+B_0$ for the same-information comparator. Subtract the learner bound and use $L\le T$ and the exploration cost in ⟨1⟩1.

**⟨1⟩3. Average over the confidence event.**
On failure the regret is at most $HT$, and failure probability is at most $\delta$. Together with ⟨1⟩2 this yields $HC(q+1)+2H(\Lambda+\Lambda^2)T\beta(q,\delta)+2B_0+\delta HT$.

**⟨1⟩4. Q.E.D.**
For $T>1$ take $\delta=1/T$. Balance the linear exploration term against the $q^{-1/2}$ estimation term in ⟨1⟩3, respecting the minimum sample size and the feasible-cover condition. The result is $O([HC\{H(\Lambda+\Lambda^2)\}^2(S+\log(EST))/p_0]^{1/3}T^{2/3}+HCq_{\min}+B_0+H)$, with $q_{\min}=O(p_0^{-1}\log(EST))$. The confidence union counts transition rows.
