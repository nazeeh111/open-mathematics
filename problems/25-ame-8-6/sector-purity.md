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

## Average over local identifications

Independently choose each identification of a six-level site with a bit and a trit by Haar measure on the six-dimensional unitary group. For every hypothetical AME(8,6), the mean purity of the entire eight-bit marginal is exactly $52046671/12867859375$, about 0.00404470. The smallest possible eight-bit purity is 1/256. The mean Rényi-2 entropy is consequently at least $-\log_2(52046671/12867859375)$ by Jensen's inequality, exceeding 7.94 bits out of eight. This concerns varying the local identifications for one fixed state.

Indeed bit purity is the expectation on two copies of the product of the eight local bit swaps. The local unitary average of a bit swap, tensored with identity on the two trits, is $aI+bF$ where F swaps the two full six-level sites, by the two-copy unitary commutant. The operator and its product with F have traces 18 and 12. Thus $36a+6b=18$ and $6a+36b=12$, giving $a=16/35$ and $b=9/35$. Independence and the swap identity give the mean as
$$
\sum_{s=0}^8 {8\choose s}(16/35)^{8-s}(9/35)^s 6^{-\min(s,8-s)}.
$$
This uses purity of the global state for the sizes above four. In particular at least one splitting has effective Schmidt rank (reciprocal purity) exceeding 247. For any integer $1\le r<256$, the fraction of identifications having effective Schmidt rank at most r is at most $(52046671/12867859375-1/256)/(1/r-1/256)$ by nonnegativity of the purity excess. The bound at r=9 is below 0.13 percent, and at r=128 it is below 3.55 percent.

## One splitting for all 28 six-site marginals

A hypothetical AME(8,6) admits a common local bit–trit identification in which every six-site marginal has more than one bit of coherent information from its bits to its trits. For a six-set U let $p_U$ be the purity of its six trits. The trit-swap twirl exchanges the two coefficients in the bit-swap calculation above. Thus
$$
\mathbb E p_U=\sum_{s=0}^6{6\choose s}(9/35)^{6-s}(16/35)^s6^{-\min(s,8-s)}
=833699/472696875 .
$$
Every $p_U$ is at least $1/729$. There is a splitting where the sum of the 28 nonnegative excesses above $1/729$ is at most its mean. For that same splitting **every** purity obeys
$$
p_U\le 1/729+28(833699/472696875-1/729)=2501263/202584375<1/80.
$$
The trit entropy is at least $-\log_2 p_U>\log_2 80$. Since the joint six-site entropy is $\log_2 36$, the coherent information exceeds $\log_2(80/36)>1$ bit on all 28 sets. This simultaneous statement chooses the local identification. The [purity ceiling of 7/90](six_sector.md) applies to every identification.
