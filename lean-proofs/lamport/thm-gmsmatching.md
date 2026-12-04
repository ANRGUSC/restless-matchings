**⟨1⟩1. Upper-bound the oracle by the balanced dual.**
Let $B=\sum_e w_e$. Each edge has two endpoints, so summing the vertex balance equations gives $\sum_v\lambda_v=2B$. Dual feasibility in the occupation relaxation gives $g_Q\le3B$, including for a full-assignment oracle using all its feedback.

**⟨1⟩2. Lower-bound charged reward plus potential drift by $B$ per slot after clearing.**
Charge a designated play its previously observed reward. Use the capped-age potential $\Phi_e(k,y)=v_{e,k}+w_e(\min\{y,t_{e,k}\}-1)$ on retained edges.

**⟨2⟩1. Account for each edge.**
A selected good edge has threshold one by Lemma 6. A selected ready bad edge has $y\ge t_{e,k}$ and nonnegative potential drift coefficient $\Delta v_{e,k}$. Tightness and monotonicity give charged reward plus expected drift at least $c_e+w_e$ on either selected type. An unselected nonready bad edge gains $w_e$. An unselected ready edge has zero drift, and all good edges are selected.

**⟨2⟩2. Use maximality to cover the ready edges.**
For the designated matching $M$, the selected endpoint charge is $\sum_{v\in V(M)}\lambda_v$. At balance this is $\sum_e w_e|e\cap V(M)|$. Every good or ready edge touches a covered endpoint. Add the nonready credits to obtain at least $B$.

**⟨1⟩3. Pass from the slot bound to both average-reward guarantees.**
Telescope ⟨1⟩2. Finite mean clearing time, bounded endpoint potentials and at most one endpoint reward difference per edge disappear after division by the horizon. Admissible completion preserves the designated observation law and adds nonnegative reward. Thus the limit inferior is at least $B\ge g_Q/3$ by ⟨1⟩1.

**⟨2⟩3. Allow a price residual.**
At inexact prices the sum of residuals over any vertex subset has magnitude at most $\xi$. The oracle bound becomes $3B+\xi$ and the drift bound becomes $B-\xi$. For $B>0$, $\xi\le\eta B$ gives factor $(3+\eta)/(1-\eta)\le3+\epsilon$ under the stated bound on $\eta$. If $B=0$, the residual condition makes the upper bound zero.

**⟨1⟩4. Recover exact prices with polynomial bit cost.**
On an active affine piece write $F_e(c)=a_e-b_ec$ with $0\le b_e\le1$. The appendix gives the following precision and cost bounds for the rational endpoint input.

**⟨2⟩4. Bound the denominators.**
A maximizing local occupation vertex supplies the active coefficients. The price system has matrix $I+M_G\operatorname{diag}(b)M_G^\top$, whose smallest eigenvalue is at least one. Clear local basis denominators, use Hadamard's bound and then Cramer's rule on the price system to compute a common upper bound $J$ on the reduced price denominators with polynomial $\log J$.

**⟨2⟩5. Compute to sufficient accuracy.**
The gradient step contracts with smoothness bound $1+2\Delta_G$. Project and round on the appendix's dyadic grid and evaluate the edge LPs exactly at each update. Polynomially many bit operations give distance at most $1/(4J^2)$. Fractions with denominators at most $J$ are separated by at least $1/J^2$, so continued fractions recover each coordinate. The bit-complexity primitives for exact LP and continued fractions are cited to Schrijver (EXT-001).

**⟨2⟩6. Extract and run the matching rule.**
Solve the final edge LPs and test candidate endpoints for tightness to obtain thresholds on retained edges. Mark the good endpoints, scan eligible edges in a fixed order, and cap stored ages at the largest threshold. Each slot uses $O(|E|+|U|+|V|)$ comparisons and updates on polynomial-length data. Full assignments also pay for completion.

**⟨1⟩5. Q.E.D.**
⟨1⟩1–⟨1⟩3 give the balanced and residual guarantees from the observed initial labels under the allowed completions. ⟨1⟩4 gives the stated runtime using the cited arithmetic algorithms (EXT-001).
