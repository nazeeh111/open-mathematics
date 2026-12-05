# Coupling decision flows by deleting a chosen rejection

Let the longer horizon be $N=k+R$, $R\ge1$, and the shorter horizon be $n=N-1$. At a vertex $(a,b)$ the word has already used $a$ selections and $b$ rejections. Write $S^L_{a,b},Z^L_{a,b}$ for the masses leaving by selection and rejection in a unit longer flow and $S^S,Z^S$ for a shorter flow. Include forced and exhausted edges through the terminal vertex, and extend edge arrays by zero outside their diagrams.

The following finite inequalities are necessary and sufficient for a joint distribution of a long word and a marked rejection in it whose long and shortened word flows are the prescribed arrays. The path decompositions of both flows are free. The deletion may depend on the whole sampled word. Since only edge marginals enter full quantile coverage, the shorter flow obtained this way can be implemented by online quantile decisions.

1. For each selection row $0\le a<k$ and $0\le b\le R$, set $s_{a,b}=\sum_{i<b}(S^S_{a,i}-S^L_{a,i})$. Require $0\le s_{a,b}\le S^L_{a,b}$.
2. In each rejection row $0\le a\le k$, for every $0\le l\le r\le R-2$, require
$$
 \sum_{i=l}^r Z^S_{a,i}\le\sum_{i=l}^{r+1}Z^L_{a,i}.
$$
For $R=1$ the second family is empty. The first family interlaces the distributions of the number of past rejections at successive horizons for each particular selection rank. The second accounts for the fact that the *same* rejection is removed for all ranks.

**Edge decomposition.** Use two copies of the long diagram, one before and one after deletion. Selections preserve the copy. A long rejection can stay in either copy, or move from before to after (the marked rejection). A kept edge in the after copy is read at shorter coordinate $(a,b-1)$, and a kept edge in the before copy is read at $(a,b)$. If the after-selection mass at $(a,b)$ is $s_{a,b}$, the shorter selection equation is
$$
 S^S_{a,b}=S^L_{a,b}-s_{a,b}+s_{a,b+1}.
$$
The after mass starts at zero when $b=0$, giving exactly requirement 1. Its last value at $b=R$ equals $S^L_{a,R}$ because each selection rank has total mass one in both words.

Fix a rejection row and suppress $a$ from the notation. Write $P_b,H_b,K_b$ for long rejection mass kept after deletion, deleted here, and kept before deletion, respectively. Set $P_0=P_R=0$ and $Z^S_{R-1}=0$. Matching shorter and longer rejection masses forces
$$
 K_b=Z^S_b-P_{b+1},\qquad
 H_b=Z^L_b-Z^S_b-P_b+P_{b+1},\qquad 0\le b<R .
$$
The smallest nonnegative choice consistent with $H_b\ge0$ is $P_{b+1}=\max(0,P_b+Z^S_b-Z^L_b)$, starting at zero. Any feasible choice dominates this recursion termwise. Thus the greedy sequence succeeds exactly when $P_{b+1}\le Z^S_b$ at each step, including the final zero. Expanding the recursion gives $P_{b+1}=\max(0,\max_{l\le b}\sum_{i=l}^b(Z^S_i-Z^L_i))$. Requiring $P_{b+1}\le Z^S_b$ gives requirement 2 with $r=b-1$; the case $l=b$ holds by nonnegativity.

It remains to match the two kinds of edges into paths. Extend $s_{-1,b}=s_{k,b}=0$ and use zero incoming rejection edges at $b=0$. Subtract shorter and longer flow conservation and sum across the columns before $b$. This yields
$$
 s_{a,b}-s_{a-1,b}=Z^L_{a,b-1}-Z^S_{a,b-1}-\mathbf1_{(a,b)=(k,R)}.
$$
The right side is $P_{b-1}+H_{b-1}-P_b$ minus the sink indicator, with the first two terms zero at the left boundary. Hence the after copy conserves at every vertex with unit outflow into its terminal sink. Subtracting from the total long flow gives conservation in the before copy with unit input at $(0,0)$. A path decomposition of this nonnegative acyclic flow now samples words with exactly one marked rejection. This proves sufficiency as well as necessity. The greedy row recursions test the conditions in $O(kR)$ operations.

Selection interlacing alone is insufficient. With two selections, the longer word 0110 and the shorter word 101 satisfy the selection conditions. The short word has a rejection between its selections while the long word has none. Row $a=1$ violates requirement 2.

## Implication for the horizon problem

For a full flow $X$ at horizon $t$, its guarantee $r$ requires $\sum_s\min(qx_s,y_s)\ge r B_{t,k}(q)$ for every $q$, where $x_s,y_s$ are its visit and selection masses. One may optimize a common guarantee over the above two-mode diagram by imposing both sets of coverage inequalities. For each fixed $q$ these inequalities split into finitely many linear constraints (choose one term of each minimum). If the common optimum is at least $\operatorname{val}(k,N)$, the desired adjacent comparison follows.

A strict upper bound below a trial guarantee also admits a finite certificate. At an infeasible trial, compactness of the two-mode flow polytope gives a finite infeasible subfamily of the layer and cut constraints. Finite linear minimax then supplies a convex combination of their trial slacks whose maximum over the polytope is negative. For any such combination the maximum is the longest path score on the two-mode diagram, since every unit flow decomposes into paths. A certificate for failure of this joint test would rule out that deletion strategy while leaving the unrestricted adjacent comparison open.

Run `python3 verify.py` to replay all 8,780 deterministic word pairs through eight draws and the mixed-flow construction checks. The [Lean verification](lean/README.md) proves minimality of the greedy post-deletion row mass and its nonnegative row splitting. The interval and path-conservation arguments appear above. For the special rule that deletes each rejection with equal probability, [four exact joint upper bounds](uniform/README.md) rule out transfer from every optimal long flow in those games.

At nine draws the [rank-weighted repair](../rank-repair/README.md) works for every optimal longer flow when the second rejection has double weight.

For any fixed capacity of at least two and any interior hit probability, [one normalized layer can lose under every deletion](adaptive-layer.md) at all sufficiently long horizons, even when the rule knows the flow and sees the entire word. The question about transferring the minimum over layers remains open.
