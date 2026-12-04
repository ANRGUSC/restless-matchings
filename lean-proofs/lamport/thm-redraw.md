**⟨1⟩1. Fit a feasible redraw model and cap its planning ages.**
For real bounds choose rational $0<p'_0\le p_0$ and $\rho\le\rho'<1$. For rational inputs use the supplied bounds directly. Below, use the bounds selected in this way.

**⟨2⟩1. Control estimation error.**
Project the empirical rows in maximum row TV onto $Q=\theta I+\mathbf1\omega^\top$ with entries at least $p_0$, $0\le\theta\le\rho$, $\omega\ge0$ and $\sum_j\omega_j=1-\theta$. Truth is feasible, so Lemma 1 gives the confidence radius $\beta$.

**⟨2⟩2. Control truncation error.**
Choose the least $D\ge1$ with $T\rho^D\le1$, hence $D\le1+\Lambda\log T$. The power law $Q^y(k,\cdot)=\theta^y\delta_k+(1-\theta^y)\pi$ makes the capped switching factor monotone up to $D$ and constant thereafter. Capping costs at most $\rho^D$ in TV. Lemma 2 gives total predictive error $u=\Lambda\Delta(P,Q)+\rho^D$.

**⟨1⟩2. Compute prices and deploy a full assignment.**
Linearize absolute row errors. Each edge fit has $O(S^2)$ variables and inequalities. The cited exact rational LP algorithm returns a polynomial-length fit (EXT-001). Coefficients through age $D$ use $O(D)$ times its bit length. Run rounded price iteration to total residual at most $\xi=1/T$. Complete the designated matching and ignore fillers. The true powers satisfy $P_e^aP_e^b=P_e^{a+b}$, so the designated observations have the required law even if capped planner kernels do not compose.

**⟨1⟩3. Accumulate regret against the finite-horizon full-assignment optimum.**
The dual upper bound $3B+\xi$ and drift lower bound $B-\xi$ give $\kappa=4\xi/3$ in Lemma 7. Use $\delta=1/T$ for $T\ge2$. The expected clearing time is at most $E/p_0$, since each play can reach a bad minimum-potential state.

**⟨2⟩3. Sum the block bound.**
For a feasible cover of length $\tau=C(q+1)$ with sufficient $q$, sum Lemma 7 over exploitation and apply Lemma 3's bridge. Prediction costs $HT((1+\Lambda)/3+1/p_0)(\Lambda\beta+\rho^D)$. The other terms are $4T\xi/3+(H\tau+B_0+HE/p_0)/3+E(2+2/p_0)+\delta HT$.

**⟨2⟩4. Choose the cover length.**
For fixed parameters the total is $O(q+T\sqrt{\log(2T)/q}+T\rho^D+T\xi+1)$. Take the least positive $q$ with $C^2q^3\ge T^2\lceil\log_2(2T)\rceil$. The cover fits and meets the sampling threshold for sufficiently large $T$, and $T\rho^D,T\xi\le1$. At the finitely many smaller horizons an unfinished cover costs at most $HT$, absorbed by enlarging $C_0$. The shorter cover used in the heterogeneous experiment instead gives a square-root logarithmic factor.

**⟨1⟩4. Count the bit cost for rational inputs.**
The appendix counts $|E|$ fitting LPs, $k|E|$ update LPs and $|E|$ final LPs. A deterministic solver and tie rule use only counts and supplied data. Counts take $O(\log(2T))$ bits. Binary search obtains $q$, and repeated multiplication obtains $D$. Edge predictions use $O(S^2D)$ rational entries of polynomial length. For $\xi=1/T$ the update count grows logarithmically with $T$. Extract thresholds, scan for a designated matching, and pair free endpoints to complete it. These bounds use numerical $\Lambda$ through $D$ and the exact LP primitive (EXT-001).

**⟨1⟩5. Q.E.D.**
⟨1⟩1–⟨1⟩3 yield $\mathrm{Reg}_T^{(3)}(P)\le C_0T^{2/3}(\log(2T))^{1/3}$ for the same learner at every horizon, with the stated graph, state-size and regularity dependence. ⟨1⟩2 and ⟨1⟩4 give polynomial bit cost for fitting, preprocessing and each scheduling decision with rational supplied inputs (EXT-001).
