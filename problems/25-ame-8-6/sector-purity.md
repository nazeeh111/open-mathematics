# Entanglement required between all bits and all trits

The [split-moment certificate](split_purity.md) gives the stronger purity upper bound $3/16$. The argument below is an independent hand calculation.

Choose any identification of each local six-dimensional space with a bit and a trit. In any AME(8,6), let $\lambda$ be the largest squared Schmidt coefficient across the cut separating the eight bits from the eight trits. Then
$$
\lambda\le \frac{35}{51},\qquad
\operatorname{Tr}(\rho_{\rm bits}^2)=\operatorname{Tr}(\rho_{\rm trits}^2)\le \frac{1481}{2601}.
$$
In particular every pure bit–trit product tensor has squared overlap at most $35/51$ with a solution in this local identification. This conclusion allows arbitrary Schmidt vectors and coefficients.

For a normalized pure eight-qutrit vector $v$, let $P_s$ be the mean purity on $s$ sites. Use a Hermitian operator basis at each site with identity as first element and $\operatorname{Tr}(E_iE_j)=3\delta_{ij}$. Let $A_j$ be the sum of squared expectations of product basis operators of support size $j$ in $v$. Then $A_0=1$, $A_j\ge0$ and
$$
\binom8s3^s P_s=\sum_{j=0}^s\binom{8-j}{s-j}A_j.
$$
This follows by expanding each reduced density matrix in the product operator basis and counting the subsets containing each support.

Let $F_i$ swap two copies at site $i$. Since $P_s=P_{8-s}$ for a pure state, expanding the positive operator $\prod_i(I-F_i)$ on two copies and substituting the last identity gives
$$
0\le81\sum_{s=0}^8(-1)^s\binom8sP_s
=-32-19A_1-3A_2-A_3+A_4 .
$$
Thus $A_4\ge32$ and $P_4\ge(70+32)/(70\cdot81)=17/945$.

The trit sector $\sigma$ of an AME has four-site marginals $I_{81}/81$. If $v$ is a unit eigenvector of $\sigma$ for $\lambda$, then $\sigma\succeq\lambda|v\rangle\langle v|$. Taking partial traces shows $v_S\preceq I_{81}/(81\lambda)$ for every four-site reduction of $v$. Hence each such purity is at most $1/(81\lambda)$. The preceding lower bound for their average yields $\lambda\le35/51$. The probability vector $(35/51,16/51,0,\ldots)$ majorizes the Schmidt spectrum: its largest entry is at least $\lambda$ and its first two entries already sum to one. Summing squares gives the purity bound. Maximizing the squared overlap with a bipartite product vector gives the largest squared Schmidt coefficient.

An independent two-copy calculation for general four-uniform mixed states gives a weaker sector bound using only linear inequalities on mean purities. [Exact rational check](sector_purity.py). Its swap inequalities average the positive projectors $\prod_{i\in K}(I-F_i)\prod_{i\notin K}(I+F_i)$ over $|K|$. The coefficients printed by the script give a nonnegative combination with value $27/40-P_8$ on bits and $373/405-P_8$ on trits.
