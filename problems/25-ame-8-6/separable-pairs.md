# At most three separable six-site marginals in any common splitting

Fix an identification of each quhex with a bit and a trit. For an AME(8,6), form a graph G on the eight sites by putting an edge e whenever the marginal on the six sites outside e is separable between its bits and trits. Then G has at most three edges. In particular **at least 25 of the 28 marginals are entangled in every splitting**.

Write b and t for the full eight-bit and eight-trit states. They have the same nonzero spectrum. On an edge complement U the [pure-code product-ray theorem](six_cws.md#product-rays-without-a-binary-stabilizer-assumption) gives an orthonormal decomposition of the normalized projector into 36 products $b_i\otimes t_i$, where the trit vectors are orthonormal. A Schmidt decomposition of the full AME attaches orthonormal vectors on the two omitted quhexes to these 36 products. Tracing all trits shows that b is separable across e versus U. The marginal $t_U$ is a flat rank-36 state.

## Two disjoint edges force flat rank 16

Let X and Y be disjoint graph edges and let T be the four other sites. Write $Q_{XT}=36t_{XT}$ and similarly for TY. Their lifts to eight trits have pair-product trace 16, since tracing over either outer pair gives $36I_T/81$. The support of t lies in their range intersection, whose dimension is at most the pair-product trace (decompose each projector into the common support and its orthogonal complement). Thus $\operatorname{rank} b=\operatorname{rank}t\le16$.

For any separable state its rank is at least the rank of each marginal and its entropy at least the entropy of each marginal. For the rank statement use $\rho\preceq I\otimes\rho_2$ termwise in the separable decomposition and whiten $\rho_2$ on its support. For the entropy statement use concavity of conditional entropy or apply operator monotonicity of the logarithm to the same inequality on the support. The state b separates across X and across Y. Tracing X preserves the separation Y versus T. Consequently $S(b)\ge S(b_{TY})\ge S(b_T)=4$ bits and $\operatorname{rank} b_{TY}\le\operatorname{rank} b\le16$. It follows that b and $b_{TY}$ are both flat rank 16. So is $b_{XT}$.

A flat rank-16 separable state on Y,T with $b_T=I/16$ has projector of the form $\sum_\alpha |c_\alpha\rangle\langle c_\alpha|_Y\otimes R_\alpha$ where the $R_\alpha$ are orthogonal projections resolving the identity on T. Here is a direct proof. For a pure-product ensemble of the state, $I_Y\otimes b_T-b_{TY}$ is a positive sum of $(I-|c_i\rangle\langle c_i|)\otimes|v_i\rangle\langle v_i|$. It annihilates every ensemble vector because $16b_{TY}$ is the range projector. Distinct Y rays must therefore have orthogonal T spans. Grouping equal Y rays gives the claimed form. The same description holds for $16b_{XT}$.

These two lifted bit projectors have pair-product trace 16 by their common flat T marginal. Their range intersection contains the support of b, already of dimension 16, so they commute and their product is $16b$. Taking matrix entries on X and Y shows that the two families of T coefficient matrices commute across families. Within each family they commute by the preceding form. In a simultaneous eigenbasis of T one obtains
$$
 b=\frac1{16}\sum_{\lambda=1}^{16}
   |v_\lambda\rangle\langle v_\lambda|_T\otimes
   |a_\lambda\rangle\langle a_\lambda|_X\otimes
   |c_\lambda\rangle\langle c_\lambda|_Y .
$$
The $v_\lambda$ are orthonormal. The $a_\lambda\otimes c_\lambda$ are also orthonormal because $b_{XY}=I/16$.

## The two pair bases are Cartesian

For the edge X the global bit state has a positive ensemble decomposition into $|b_i\rangle\langle b_i|_{TY}\otimes q_i$ on X, where each $b_i$ is a pure two-uniform state. Consequently for every x in the range of $q_i$, the vector $x\otimes b_i$ is in the displayed 16-dimensional range. Projecting on $v_\lambda$ on T shows that each participating $a_\lambda$ is proportional to x. In particular $q_i$ is rank one. Among all labels with that same a ray the corresponding c vectors are orthonormal. There are at most four such labels, and the Y marginal of $b_i$ has rank four by two-uniformity, so it needs all four. Every label participates for some i since the ensemble spans the range. Thus there are exactly four distinct a rays, each repeated four times with a complete c basis. Distinct a rays are orthogonal, since otherwise their complete c bases would have to be orthogonal to each other. Reversing the roles of X and Y gives four orthogonal c rays as well. The 16 vectors $a_\lambda\otimes c_\lambda$ are the Cartesian product of these two bases.

## Exclusion of a three-edge path

Take X and Y to be the end edges of a three-edge path, and put $C=X\cup Y$. Measuring T in the displayed eigenbasis leaves the pure state $a_\lambda\otimes c_\lambda$ on C. The middle graph edge separates b across one site of X and one of Y versus all other sites. The measurement on T takes place wholly on the other side. Hence the conditional pure state separates across this second cut, forcing both pair vectors to be products of single qubits.

In any orthonormal two-qubit product basis, after interchanging sites if needed, the first qubit takes a fixed orthonormal pair of values and the second qubit uses a possibly different orthonormal pair conditional on each first value. To see this, fix one vector $u\otimes v$. Every other vector uses the first ray $u^\perp$ or the second ray $v^\perp$. At least two use the same one of those rays. Their other factors form a basis, so the other two vectors also share a fixed ray on the same site.

Label a pair vector by bits h,t denoting its control and target. There is a one-site observable on the control with expectation $(-1)^h$. There is also one on the target with expectation $(-1)^t$ on all four vectors. Indeed choose orientations of the conditional target Bloch axes $n_0,n_1$ so they are not antipodal; the vector $(n_0+n_1)/(1+n_0\cdot n_1)$ has dot product one with each. Its Pauli observable has the claimed diagonal entries (only these entries are required). Applying this to both pair bases gives four one-site observables on different sites of C whose expectations at its 16 product vectors run over the four independent binary signs. Their two-site products give the corresponding sign products.

Write $x\in\mathbb F_2^4$ for the resulting label and $S_J=\sum_x(-1)^{\sum_{i\in J}x_i}|v_x\rangle\langle v_x|$ on T. For singleton J, four-uniformity forces $S_J$ to have no components on Pauli strings of weight at most three: their coefficients are joint expectations against the corresponding one-site observable on C, and both means are zero except for the identity on T, for which the sign mean is zero. Each singleton operator thus has only weight four and is fixed by the four-qubit spin flip (the antiunitary reversing each single-qubit Pauli). These operators commute, hence the spin flip fixes all their products $S_J$. For pairs J, four-uniformity excludes weights zero through two using the two-site observables above, and spin-flip invariance eliminates all odd weights. The ten operators indexed by singletons and pairs therefore all have pure weight four.

Their joint eigenprojectors $|v_x\rangle\langle v_x|$ are spin-flip invariant, so their odd-weight Pauli expectations vanish. For each such pure four-qubit vector the squared expectations of weight-two Paulis sum to six: every triple has purity $1/2$ by complementarity with a flat singleton, and summing the four triple expansions counts each pair twice. Total squared expectations across all weights equal 16 by purity, so exactly nine remain at weight four. Yet Fourier Parseval on x gives
$$
 \frac1{16}\sum_x\sum_{\operatorname{wt}(P)=4}|\langle v_x|P|v_x\rangle|^2
 =\sum_{J\subseteq[4]}\sum_{\operatorname{wt}(P)=4}|\operatorname{Tr}(S_JP)/16|^2 .
$$
Each of the ten pure weight-four sign operators contributes one to the right by its normalized Hilbert–Schmidt norm, contradicting the left side nine. Thus G has no three-edge path, even as a noninduced subgraph.

## Counting the marked pairs

Every connected component containing an edge is a star or a triangle. Indeed, a longest path has length at most two. For a path of length two, any additional vertex in that component must attach directly to its middle, and additional adjacencies would create a three-edge path. The three-cycle itself admits no additional vertex.

The [25-row exact inequality](six_count.md) excludes two incident edges together with an edge in another component. Thus as soon as two edges meet, all edges lie in a single star or triangle. The [four-leaf star certificate](six_count.md) limits a star to three edges. When no two edges meet, the [interaction-algebra dimension bound](separable-edge-algebras.md) allows at most two disjoint edges. Hence at most three pairs are marked. If three are marked, they form a triangle or share a center.

The bound applies in **every** choice of the local bit–trit splittings for a hypothetical unrestricted AME. It does not require the same 24 marginals to be entangled in different splittings. For a single marked pair a [two-copy relaxation has a rational witness](single_separable.md).
