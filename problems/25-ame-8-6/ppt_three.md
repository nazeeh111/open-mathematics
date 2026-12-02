# Full three-copy partial transpose test

The site-twirled three-copy density matrix $W$ is separable across the copies and obeys $W^{T_3}\succeq0$. The transpose uses the same computational basis at each site of copy 3. The conjugated twirl action on a site is $U\otimes U\otimes\overline U$.

Let $U_1(v)=\sum_i e_i\otimes v\otimes e_i$ and $U_2(v)=\sum_i v\otimes e_i\otimes e_i$. Then $U_i^\dagger U_i=dI$, $U_1^\dagger U_2=I$, and $E_{ij}=U_iU_j^\dagger$ are partial transposes of the two swaps involving copy 3 and the two oriented cycles. For the convention $P_g(e_{x_0}\otimes e_{x_1}\otimes e_{x_2})=\bigotimes_k e_{x_{g^{-1}(k)}}$, $E_{12}=P_{(1,2,0)}^{T_3}$ and $E_{21}=P_{(2,0,1)}^{T_3}$, with permutations written by their images of $0,1,2$.

The swap of copies 1 and 2 exchanges the $U_i$. In its symmetric and antisymmetric eigenspaces the range of $U_1\pm U_2$ is a copy of the defining representation, with squared norm factor $2(d\pm1)$. Its orthogonal complement is the corresponding irreducible traceless tensor representation. These are the three isotypic components of $U\otimes U\otimes\overline U$, with multiplicities $1,1,2$. One way to see completeness is that the commutant has dimension six, since partial transpose intertwines the commutant with the permutation span for $U^{\otimes3}$. Both traceless complements are nonzero when $d=6$, and the exhibited multiplicities already account for $1^2+1^2+2^2=6$.

For the traceless blocks the verifier tests trace against $2(d\pm1)$ times the complement projector. For the two-dimensional multiplicity space, trace against $E_{ji}$ computes its $(i,j)$ congruence entry using the spanning vectors $U_1,U_2$. Both operations differ from an orthonormal matrix compression by positive scaling or invertible congruence. Undoing the transpose in each trace yields polynomials in the original six local permutation observables.

Site permutation symmetry gives an action of $S_n$ on the natural-representation multiplicity factors. With $m$ such factors, the test covers each $\operatorname{Sym}^{m-2k}\mathbb C^2\otimes(\det)^k$, $0\le k\le\lfloor m/2\rfloor$, by using $k$ alternating pairs and all weights on the remaining symmetric factors. One alternating pair contributes the determinant polynomial up to a positive factor of two. The verifier retains the full symmetric weight basis. This yields 95 blocks covering the partial transpose across copy 3.

## Exact feasibility certificate

Set the three previously free orbit moments to the following rationals, with all other moments supplied by the exact contraction rules.

| Orbit inventory | Moment |
|---|---:|
| $(0,2,2,1,1,2)$ | $1/1679616$ |
| $(0,2,3,0,0,3)$ | $1/1679616$ |
| $(1,1,1,2,2,1)$ | $1/10077696$ |

All 95 partial-transpose blocks are positive semidefinite by rational Schur complements with a kernel check at each zero pivot. This establishes feasibility of the PPT test with those moment equations. Setting the free moments to zero fails the block with six defining-representation sites, two antisymmetric traceless sites, and zero alternating pairs. The verifier's default run tests both assignments.

The same assignment passes ordinary three-copy permutation positivity in the companion verifier. The companion reduction also finds that the two-copy PPT kernel moment equalities already follow from the fixed contraction moments. Thus the witness satisfies those constraints jointly. See [ordinary positivity and kernel calculations](enumerator.md).
