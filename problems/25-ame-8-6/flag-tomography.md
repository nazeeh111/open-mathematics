# A four-uniform five-site state determined on its support by three-site measurements

There is an explicit rank-216 projector P on five six-level sites for which P/216 is four-uniform and the compressions of the operators on at most three sites span **all 46,656 logical matrices**. Thus any two states supported on P with identical three-site marginals coincide. More strongly, if a sixth six-level site is adjoined while keeping the original state and all four-site marginals flat, the six-site state must be $(P/216)\otimes(I/6)$. Its rank 1,296 excludes it as the reduction of a pure eight-party state, whose rank across six versus two cannot exceed 36.

For the uniqueness statement, positivity confines every extension to the range of $P\otimes I$. For each traceless observable on the additional site, pairing against any three-site observable on the old system gives zero by four-uniformity. Full compression span makes the entire associated logical matrix zero. Expansion in a local operator basis gives the product state claimed above. This also tests general candidate five-site projectors: the complement of the compressed space, under the Hilbert–Schmidt product, must contain at least 105 independent directions for a purification to AME(8,6). Indeed the three purifying sites jointly have a flat state on 216 dimensions, and their three spaces of traceless single-site operators have 35 dimensions each. Their transposed images under the Schmidt identification must pair to zero with all three-site errors. Having 105 free directions alone is insufficient to realize the required tensor factors.

## Projector

Use the real 60-entry AME(4,6) [from Pandya's Table 1](https://arxiv.org/html/2610.16673v1). Take its last leg as the logical input to the isometry V and site zero as the translated site. Write $D(x,z)=X^xZ^z$ with $ZX=\zeta XZ$ for a primitive sixth root. For $u=(x,z)$ let $B_u=(D(u)\otimes I)|\Phi_6\rangle$. Use the isometry sending sector $(u,k)$ to
$$
 (D(\pi(u))\otimes I\otimes I)V|k\rangle\otimes B_u .
$$
The permutation is the list PERM in the [verifier](flag_tomography.py), with indices $6x+z$. Its range projector is P. Permuting the error labels among Bell flags preserves four-uniformity: the 36 three-site isometry ranges partition the old triple, the flag reductions on one site are flat, and each sector projector has flat two-site reductions on the triple. [Five-site construction](flag_extension.md)

## Rank verification

For a fixed difference $\delta=(d_x,d_z)$ in the flag labels, consider the blocks with ket u and bra $v=u+\delta$. The 36 choices of u contribute 36 matrix entries each, hence 1,296 operator coordinates. All operators on the three old sites give arbitrary blocks for $\delta=0$, because the translated sectors there are mutually orthogonal and exhaustive.

For $\delta\ne0$ first use $|B_v\rangle\langle B_u|$ and arbitrary errors on one old site. These can isolate any single u block. Put $a=\pi(v)$, $b=\pi(u)$, and $j=b-a$. Up to a nonzero phase, errors on the second or third old site compress to $V^\dagger(D(j)\otimes E\otimes I)V$ or $V^\dagger(D(j)\otimes I\otimes E)V$. Errors on the translated site span the scalar matrices by the AME isometry condition. The verifier forms a nullspace basis for all these rows. Across a fixed difference the resulting space has between 26 and 89 dimensions in the modular calculation.

Next use two-site Weyl errors on the old triple and a single Weyl on a flag site. In the first flag position take $D(\delta)$, giving the multiplier $\zeta^{d_z u_x}$ at u. In the second position one can instead use $D(-d_x,d_z)$, giving $\zeta^{d_x u_z}$ up to a common scalar. Each choice acts entirely in this one difference. If the error on the translated old site is $D(e_x,e_z)$, the central product $D(a)^\dagger D(e)D(b)$ is $D(e+b-a)$ times
$$
 \zeta^{a_z(a_x-e_x-b_x)+e_zb_x}.
$$
These formulas determine the compressed rows using only the four-party source. For each difference, the verifier uses 400 deterministically selected two-site Weyls and both flag multipliers. Their restrictions eliminate the entire remaining nullspace for all 35 nonzero differences.

Run `python3 -B flag_tomography.py` with NumPy. The computation works over the prime field of order 97 using compatible evaluations of $\sqrt 2$ and $\zeta$, which generate disjoint quadratic fields over the rationals. Common nonzero normalization factors may be dropped. The finite-field rank is a lower bound on complex rank, and the final rank exhausts the logical space. The original tensor table is shared with the [four-party verifier](ring_search.cpp).

In particular this marginal cannot participate in even one saturated six-set containing it in the [projector optimization](marginal-compatibility.md#what-saturation-on-just-one-six-set-would-imply): that would require a rank-36 four-uniform extension, while the unique extension has rank 1296.
