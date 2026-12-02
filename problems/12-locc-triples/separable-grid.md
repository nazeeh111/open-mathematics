# A finite SDP with a uniform error bound for separable discrimination

For any input triple, write $e$ for the optimal equal-prior one-copy error over separable measurements. The following finite programs bound $e$ from both sides. In particular a strictly positive separable error, if one exists on an original ququart triple, has a finite certificate. A zero separable error leaves the unrestricted LOCC question open.

Let $d$ be the local dimension, $Q_i=\sum_{j\ne i}P_j$, and choose any even integer $N\ge2$. For a Hermitian $d^2$-by-$d^2$ matrix $Z$ set
$$
 A_i(x)=(\langle x|\otimes I)(Q_i-Z)(|x\rangle\otimes I).
$$
In each of $d$ charts fix one coordinate of $x$ to one and take the real and imaginary parts of every other coordinate from $-1,-1+2/N,\ldots,1$. Define $b_N$ as the maximum of $\operatorname{tr}(Z)/3$ subject to $A_i(x)\succeq0$ for all three labels on this finite grid. Then
$$
 \max\{0,b_N-4d^2/(3N^2)\}\le e\le b_N .
$$
For a **lower** certificate any one grid-feasible $Z$ of nonnegative trace can replace the maximizing witness on the left. A positive lower bound excludes LOCC, including exact protocols with unbounded rounds and vanishing-error sequences. The bound on the right uses the optimum or a certified upper bound on it.

**Proof.** The three-outcome separable primal minimizes $\sum_i\operatorname{tr}(Q_iM_i)/3$ with separable $M_i$ summing to the identity. Its dual maximizes $\operatorname{tr}Z/3$ subject to $Q_i-Z$ being nonnegative on all product vectors. Strict primal feasibility holds at $M_i=I/3$ by the [bipartite separable ball](https://arxiv.org/abs/quant-ph/0302102), hence conic strong duality gives $e\le b_N$. The zero witness is feasible. For a grid-feasible witness of nonnegative trace, the diagonal Alice blocks $D_a$ of $Q_i-Z$ are positive semidefinite since the charts include the standard basis vectors. Their traces sum to $2-\operatorname{tr}Z\le2$, so $\sum_a D_a\preceq2I$.

Take an arbitrary ray and divide by a largest coordinate to enter one of the chart cubes. Independently round each of its $2(d-1)$ real chart coordinates to the neighboring grid endpoints with its original value as mean. The variance is at most $1/N^2$. Expanding the conditional matrix at the random grid vertex $y$ gives
$$
 \mathbb E A_i(y)=A_i(x)+\sum_l \operatorname{Var}(y_l) D_{a(l)} .
$$
Cross terms vanish by independence and centering. Each nonanchor block appears twice. The sum is at most $4I/N^2$. Thus $A_i(x)\succeq-4I/N^2$ everywhere. Replacing $Z$ by $Z-4I/N^2$ adds $4\|x\|^2 I/N^2$ to this conditional matrix, and $\|x\|\ge1$ on the chart. The shifted witness is feasible for the exact dual. Its trace cost proves the bound. Existence of a finite-grid maximum also follows by compactness on the nonnegative-trace feasible set: the diagonal blocks are bounded, and the samples $e_a\pm e_b$ and $e_a\pm i e_b$ bound both Hermitian parts of each off-diagonal block through the two corresponding matrix inequalities. All constraints are closed.

[check_separable_grid.py](check_separable_grid.py) accepts a proposed rational-complex witness and three rational-complex unitary encodings. It checks exact unitarity, Hilbert–Schmidt orthogonality and every grid inequality with integer arithmetic. Supply a JSON file as its only argument. Its docstring specifies the format. With no argument it runs a dimension-two control, three Bell states, using $N=8$. On that control $Z=\sum_iP_i-I/2$ has trace one and the finite test certifies error at least $1/4$. This control exercises positive detection. It has a different local dimension from entry 12. The new four-dimensional witness sought here would require a positive bound on a ququart triple.

There is also an exact dimension-four zero-error control. On the diagonal ququart fixture in [check_detector_twirl.py](check_detector_twirl.py), the four-outcome product measurement uses only flat Alice rays with fourth-root phases. After fixing one component to one, every such ray belongs to every even grid. Assign the unused Bob label uniformly among the three answers. This supplies a perfect feasible primal measurement even with the grid restriction, forcing $b_N=0$ there by weak duality and the zero witness.

For upper bounds on LOCC success, [separately concave potentials of total degree at most three](locc-polynomial-degree.md) attain exactly the separable bound after optimization.
