# The exact class-eight quotient

Write $G=G_4$. The eighth lower central factor has binary dimension 60, and
$$
|G/\gamma_9(G)|=2^{224}.
$$
The class-eight quotient itself satisfies the pair law for all its involutions.

**Upper certificate.** Use the four digits 0, 1, 2, 3 for the marked generators, with juxtaposition denoting multiplication. The word $w=12123121323$ involves only the last three generators. Its square is the identity in the [exact rank-three model](lower.md), as checked by table multiplication. The known order $|G_3|=2048$ identifies the marked model with the universal rank-three group. Thus $w$ is square-one under every square-one substitution into $G$, and our marking satisfies $(0w)^4=1$. Permuting the marking gives 24 genuine relations.

To compute their contributions, start with the [truncated upper algebra](truncated_upper.md) at degree eight and witness depth two. Its filtered dimension bounds, starting in degree zero, are $1,4,12,36,102,276,724,1840,4539$. For each marking permutation write $X,Y$ for the positive parts of the corresponding first generator and word. Expanding the pair law gives $XYXY+YXYX=0$ in the target algebra. Prefixes of $X,Y$ through degree five suffice to compute this expression through degree eight, since all four factors have positive degree. Row-reducing the full polynomial against the existing filtered relations gives a pure degree-eight row. All 24 rows are independent, leaving the degree-eight coefficient at most 4515. Run [class8_lifted_upper.py](class8_lifted_upper.py) to reproduce the word check, the independence check, and the coefficient.

The dimension filtration equals the lower central series in the group in question, as proved in [the Jennings argument](truncated_upper.md). The known first seven factors contribute 4455 to the degree-eight coefficient of the Jennings product. The remaining contribution is the dimension of the eighth factor, hence is at most $4515-4455=60$.

**Lower certificate.** A [filtered algebra model](class8_filtered_lower.md) supplies an admissible class-eight marked group with independent leading classes of dimensions $4,6,8,18,24,44,60,60$. These dimensions sum to 224. The map from $G/\gamma_9(G)$ to that group is onto, and the upper bound gives equality of orders. Hence the map is an isomorphism. Its admissibility follows from the global check in the constructed group.

If $G$ itself has class at most eight, its order is therefore exactly $2^{224}$. The calculation does not decide whether $\gamma_9(G)$ vanishes.
