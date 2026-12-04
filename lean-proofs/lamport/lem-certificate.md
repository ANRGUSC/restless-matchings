**⟨1⟩1. Bound the planner's potentials.**
Normalize each retained edge's minimum state potential to zero. The feasible zero-potential choice gives $c+h\le1$ for positive $h$. At a minimizing state the age-one inequality gives $1\ge c+h\ge p_0\max_j v_j$. Tightness at each state's threshold then gives $c+t_kh\le1+1/p_0$. Thus the state potential has span at most $1/p_0$ and $0\le\Phi_e\le1+2/p_0$.

**⟨1⟩2. Compare the planner and true gains.**
In the planner observation process, run the true maximizing selector, designate the entire chosen matching, and track its actual ages. This is an allowed history-based partial-matching policy from the specified initial label.

**⟨2⟩1. Transfer the true Bellman equality.**
Replacing selected predictions changes expected reward by at most $Hu$. Substituting one observation law at a time changes expected true bias by at most $H\Lambda u$ by Lemma 3. Telescope the bounded bias, divide by the horizon and take the limit inferior. The planner supremum therefore satisfies $g_{\rm plan}\ge g_P-H(1+\Lambda)u$.

**⟨2⟩2. Check occupation feasibility for this selector.**
Count plays over $L$ slots. State inflow and outflow counts differ by at most one. Disjoint inter-play intervals total at most $L$ plus the initial age per edge. Pooling beyond the last breakpoint preserves its law and can only shorten that total. Subsequence limits of normalized counts satisfy flow balance, the local time limits, and the per-slot vertex capacities.

**⟨1⟩3. Transfer the slot certificate.**
Condition on the designated history and current choices. Selected edges reset to age one and every other retained edge ages deterministically. Filler feedback integrates out on true autonomous channels. The charge is known and the change in expected next potential is at most $Hu/p_0$ by ⟨1⟩1.

**⟨1⟩4. Q.E.D.**
Substitute the gain comparison of ⟨1⟩2 and the drift cost of ⟨1⟩3 in $g_{\rm plan}/\alpha-\kappa$. After initialization the true lower bound is $g_P/\alpha-Hu((1+\Lambda)/\alpha+1/p_0)-\kappa$. For a finite block the proof also charges at most $E/p_0$ expected clearing slots, since each play reaches a bad minimum-potential state with probability at least $p_0$. Telescoping costs $E(1+2/p_0)$ at potential endpoints and $E$ to convert charges to observed rewards.
