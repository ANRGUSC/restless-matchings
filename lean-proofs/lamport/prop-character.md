**⟨1⟩1. Under monotone separability, identify the rows of $P$.**
Let $\pi$ be stationary. Since $P^t(i,j)\to\pi_j>0$, divide row $i$'s age-one switching factor by its positive limiting factor. All off-diagonal entries then have the form $c_i\pi_j$.

**⟨2⟩1. Recover the diagonal as well.**
Positivity and monotonicity give $0<c_i\le1$. The row sum determines the remaining entry, giving $P(i,\cdot)=(1-c_i)\delta_i+c_i\pi$.

**⟨1⟩2. Show the keep probability is common to every row.**
Stationarity in column $j$ of ⟨1⟩1 gives $\pi_j=\pi_j(1-c_j)+\pi_j\sum_i\pi_i c_i$. Because $\pi_j>0$, each $c_j$ equals the same weighted average. Taking $\theta=1-c_j$ gives persistent redraw with $0\le\theta<1$.

**⟨1⟩3. Prove the converse.**
For a redraw matrix the off-diagonal entries of its $t$th power are $(1-\theta^t)\pi_j$. The factor is positive at age one and nondecreasing at every integer age.

**⟨1⟩4. Q.E.D.**
⟨1⟩1–⟨1⟩3 give both implications without a breakpoint restriction. In the paper's binary notation this includes positive chains with $b\ge a$. For $b<a$, the manuscript refers to Theorem 1 under regularity.
