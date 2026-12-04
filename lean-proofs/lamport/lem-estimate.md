**⟨1⟩1. Control the number of departures from a row.**
Fix an edge and an origin state $x$. Each of the last $q-1$ origins has conditional probability at least $p_0$ of visiting $x$. Iterating the conditional Laplace bound gives $\Pr[N<p_0(q-1)/2]\le e^{-p_0(q-1)/8}$.

**⟨1⟩2. Control the empirical mass of a destination subset.**
Fix a subset $F$. At visits to $x$, center its indicator at $P(x,F)$ and let $M$ be the centered sum. The departure count $N$ is random.

**⟨2⟩1. Bound the joint event at that random count.**
Conditional Hoeffding makes $\exp(\lambda M-\lambda^2N/8)$ a nonnegative supermartingale. On $M\ge rN$ and $N\ge k$, taking $\lambda=4r$ bounds the probability by $\exp(-2kr^2)$.

**⟨1⟩3. Make the bound simultaneous.**
Use the departure lower bound from ⟨1⟩1 in ⟨1⟩2. Total variation is the maximum discrepancy over destination subsets. Union over the $2^S$ subsets and the $ES$ rows.

**⟨1⟩4. Q.E.D.**
Truth is feasible, so nearest-feasible projection costs at most twice the empirical row error. With the stated lower bound on $q$, ⟨1⟩3 gives $\Delta(P,\widehat P)\le c_0\sqrt{(S+\log(c_2ES/\delta))/(p_0q)}$ with probability at least $1-\delta$.
