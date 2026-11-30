# A finite-image bound of $2^{280}$

There is a marked finitely presented group $F$ on four involutions with a surjection $F\to G_4$ whose largest finite 2-group quotient $U$ has order $2^{280}$ and exponent-two central class ten. Consequently every finite image of $G_4$ has order dividing $2^{280}$, and the finite residual of $G_4$ is $\gamma_{11}(G_4)$.

**Presentation.** The [GAP script](pquot_upper.g) constructs 31,728 relators. The marks and their conjugates have square one. For any two square-one elements $u,v$ in the universal group, $[u,v]=(uv)^2$ has square one by the pair law. Iteration builds 253 square-one witnesses. The script imposes only squares of known square-one words and fourth powers of products of such words. One additional family uses the rank-three word $12123121323$, whose square-one property is independently checked in the [class-eight verifier](class8_lifted_upper.py). Replacing an inverse marking letter with the positive letter is valid in $G_4$. The weight cutoffs omit relations and do not introduce any. These facts establish the direction $F\to G_4$ without assuming finiteness.

**Computation.** ANUPQ 3.3.2 with GAP 4.15.1, requested exponent-two class bound 13, reports the following exponents for the cumulative orders. The marked epimorphism is retained for evaluating words.

| Class | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Logarithm base two of the order | 4 | 10 | 18 | 36 | 60 | 104 | 164 | 224 | 268 | 280 |

The program reports completion at class ten. The next exponent-two central factor is trivial before reaching the requested bound. Thus higher finite 2-quotients of the presentation give no increase. The [problem README](README.md) gives the command to run, including checks of the final order and the parity substitutions. The computational proof uses the correctness of the p-quotient algorithm and its implementation.

**Transfer to $G_4$.** Every finite image of $G_4$ is a 2-group by the [Engel and Fitting-subgroup argument](upper.md), even if it acquires new involutions. In $G_4$ the exponent-two central series agrees with the lower central series, since $\gamma_i^2\subseteq\gamma_{2i}\subseteq\gamma_{i+1}$. Each finite lower central truncation is therefore a finite 2-group. The marked quotient $G_4/\gamma_{12}(G_4)$ is an image of $U$, so its class is at most ten. This proves $\gamma_{11}=\gamma_{12}$ in $G_4$, and the lower central series is constant thereafter. Every finite image kills this stable term, and $G_4/\gamma_{11}(G_4)$ itself is finite. This identifies the residual. It does not identify $U$ with that maximal finite image: further universal relations could shrink the latter. No quotient computation here establishes $\gamma_{11}=1$.

For the fixed-mark residual test the script also evaluates $[[a,a^g],[a,a^g]^h]$ at all 256 pairs of marking-parity representatives in $U$, obtaining the identity in every case. [Why these substitutions suffice and how they lead to two normal-closure tests](two-tests.md)
