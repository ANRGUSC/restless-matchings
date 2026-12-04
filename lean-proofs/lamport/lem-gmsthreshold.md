**⟨1⟩1. Start from paired local optima.**
Apply finite LP duality on the candidate integer endpoints. The primal maximizes $\sum_{k,t}(r_k-c)x_{k,t}$ over balanced nonnegative flows with $\sum_{k,t}t x_{k,t}\le1$. Since the optimal time price $h=w_e$ is positive, the time constraint is tight and some state has positive play mass.

**⟨1⟩2. Propagate positive mass to every state.**
From a state of positive play mass each positive switching arc carries positive flow because $f_k(t)\ge f_k(1)>0$. State-flow balance gives positive mass at the successor, and strong connectivity reaches every state.

**⟨1⟩3. Extract a tight endpoint.**
By ⟨1⟩2 each state has some $x_{k,t}>0$. Complementary slackness in ⟨1⟩1 makes its dual constraint tight, so the smallest such endpoint $t_{e,k}$ exists for the chosen normalized optimal potential.

**⟨1⟩4. Q.E.D.**
When $\Delta v_{e,k}<0$, the slack grows strictly with age because $h>0$ and the switching factor is nondecreasing. Feasibility from age one and tightness from ⟨1⟩3 force $t_{e,k}=1$.
