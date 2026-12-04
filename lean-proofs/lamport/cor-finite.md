**⟨1⟩1. Bound the error of one capped prediction.**
At true ages, contraction bounds the distance to the fitted prediction using the capped age by $u=\Lambda\Delta(P,Q)+\rho^D$.

**⟨1⟩2. Bound the error of one Bellman step.**
The observation coupling of Lemma 3 applies with the common gap capped at $D$. Optimal continuation values in either model have single-edge oscillation at most $\Lambda$. Applying ⟨1⟩1 to reward and continuation gives one-step error at most $K=H(1+\Lambda)u$.

**⟨1⟩3. Pay for the two block comparisons.**
Bellman induction with ⟨1⟩2 costs at most $LK$ between optimal block values. Under the true law, telescoping the fitted maximizing selector's Bellman equalities costs another $LK$.

**⟨1⟩4. Q.E.D.**
The true block optimum is at least $Lg_P-B_0$. Use the upper bridge of Lemma 3 and pay for exploration as in Theorem 1. Of the two errors in ⟨1⟩3, the extra part due to capping totals at most $2TH(1+\Lambda)\rho^D\le 2H(1+\Lambda)$. The finite backward induction can still take exponential time in $E$.
