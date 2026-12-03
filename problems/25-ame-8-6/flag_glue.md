# Gluing two three-site codes with a pair of flags

Let $V,W:\mathbb C^6\to(\mathbb C^6)^{\otimes3}$ be isometries whose normalized four-party Choi states are AME. Let A and C be their output triples and B a two-site flag. At a distinguished site in A take a unitary error basis $P_u$ and translate $V_u=P_u V$; define $W_v$ likewise on a distinguished C site. Here $u,v$ range over 36 labels. The images of the 36 translates of V are pairwise orthogonal and exhaust the triple. Indeed, compression of any single-site operator T is $V^*T V=(\operatorname{Tr}T/6)I$, by the flat two-site marginal including the Choi reference. Consider states
$$
  \sum_u c_u |b_u\rangle_B (V_u\otimes W_{\pi(u)})|s_u\rangle
$$
for orthonormal flags, a permutation $\pi$, and arbitrary normalized logical two-site states $s_u$.

Flatness of B forces $|c_u|=1/6$. Flatness of B together with either pair of A sites forces every logical $s_u$ to be maximally entangled. In fact, choose the two A sites other than the translated site. The AME Choi state supplies a unitary decoder on this pair taking the encoding V to an identity channel for its logical input tensored with a fixed maximally entangled pair between the remaining site and the decoder's auxiliary output. This follows by using the unitary balanced flattening from the logical reference and remaining site to the kept pair. The decoded marginal conditional on flag u has logical marginal equal to the corresponding reduction of $s_u$. Write $s_u=(I\otimes U_u)|\Phi_6\rangle$.

## Fixed logical coupling

If $s_u$ is fixed up to phase, keep the two unaltered sites in each triple and trace the flags. All 36 terms give the same four-site marginal because both translations act on traced sites. The decoders give two independent maximally mixed auxiliary quhexes and a pure logical pair. The marginal has rank 36 and purity 1/36. More generally this cut is perfect precisely when the 36 logical $s_u$ form an orthonormal basis. Thus choosing a unitary error basis for $U_u$ repairs this particular cut.

## Arbitrary logical coupling for Pandya encoders

For distinct flags $u,v$ and physical sites $i\in A$, $j\in C$, the four-site marginal on B,i,j has vanishing off-diagonal flag blocks. Equivalently
$$
 \langle s_v|D\otimes E|s_u\rangle=0\quad
 (D\in V_v^*\operatorname{End}(A_i)V_u,\quad
 E\in W_{\pi(v)}^*\operatorname{End}(C_j)W_{\pi(u)}).
$$
Each expression for a subspace abbreviates the image of the entire single-site matrix algebra under the indicated compression. Since both logical vectors have full Schmidt rank, the displayed complex bilinear pairing on the two matrix spaces is nondegenerate (transpose and left and right multiplication by unitaries identify it with the trace pairing). Thus the two subspace dimensions must sum to at most 36 for every distinct pair and every choice of i,j.

Take the real 60-entry AME(4,6) in [Pandya's Table 1](https://arxiv.org/html/2610.16673v1) on each side. Any of its four legs may be logical and any other leg may carry the translations. Use cyclic Weyls $X^x Z^z$ in the displayed alphabet, with $(x,z)\in(\mathbb Z/6)^2$. At a site i different from the translated site the error commutes with both translations, so its image depends up to scalar only on the difference between u and v. For each of the 12 choices of logical and translated legs, the maximum dimension over its two remaining sites is at least 17 for every nonzero difference and at least 22 for 34 of the 35 differences. Take any one of these 34 differences in A. The corresponding C difference is nonzero for every permutation $\pi$. The dimension sum is at least 39, giving a contradiction. This applies to arbitrary logical Bell unitaries, branch phases and orthonormal choices of flags.

The [verifier](flag_glue.py) reads the [coefficient data](ring_search.cpp) and performs exact modular elimination on the matrices of single-site matrix units. For leg order (logical, translated, tested, spectator), entry $(i,j; l,m)$ is proportional to
$$
 \sum_{r,t} T_{l,r+x,i,t} T_{m,r,j,t}\,\zeta_6^{zr}.
$$
Reduction uses the prime 97, a square root of two and a primitive sixth root. This gives a ring homomorphism from the coefficient ring: $\mathbb Q(\sqrt2)$ is real and $\mathbb Q(\zeta_6)$ is imaginary quadratic, so their intersection is rational. Both common normalization factors are irrelevant for rank. A nonzero minor after reduction proves the same lower bound over the complex numbers. Run `python3 -B flag_glue.py` with NumPy from this directory.

## Relabelled Weyls

The obstruction also holds under independent permutations of the local six symbols on the translated sites. Changes on the other legs can be absorbed into external local unitaries or the unrestricted logical coupling. The set of Weyls, up to scalar, is invariant under the 12 affine permutations $r\mapsto\pm r+c$ of the alphabet. It suffices to check 60 representatives per leg choice. The command `python3 -B flag_glue.py --relabel` verifies all 720 combinations. For each representative and each difference with shift part 1, 2 or 3, the larger of the two compressed dimensions is at least 19. Taking adjoints gives the same bound for shift 4 or 5. Thus for each fixed label u at least 30 of the 35 other labels give a dimension of at least 19. The corresponding two sets of good partners in A and C intersect in at least 25 labels even after arbitrary syndrome permutation. This gives a sum at least 38.

For each fixed pair of orientations, the same contradiction holds on an open dense set of arbitrary unitary basis changes on the two translated sites. Indeed each modular rank witness at the identity shows a corresponding complex minor is a nonzero real-analytic function on the connected unitary group. The finite intersection of their nonvanishing sets is open dense. The argument does not decide every exceptional nonpermutation basis change, nor does it classify pairs of arbitrary three-site codes.

## Restriction on arbitrary purifications of the five-site marginal

Fix just the flagged five-site state $\rho_{AB}=216^{-1}\sum_u V_uV_u^*\otimes |b_u\rangle\langle b_u|$. Its eigenvectors $V_u|l\rangle\otimes b_u$ are orthonormal. An arbitrary purification on the remaining three six-level sites consequently has the displayed gluing form with a standard logical Bell vector and 36 isometries $W_u$ of mutually orthogonal ranges on C. If the purification were AME, measuring u gives a state whose reduction to any two C sites is flat (use the four-site reduction containing B and those sites). Hence every $W_u$ has an AME four-party Choi state, by complementarity for its reference and three outputs.

For the Pandya A encoder in the standard cyclic basis, the exact 22-dimensional lower bound on A requires
$$
 \dim W_v^*\operatorname{End}(C_j)W_u\ \le 14
$$
at *each* C site for 34 out of 35 nonzero differences $u-v$. The other difference gives an upper bound 19. This conclusion allows arbitrary isometries on C, without assuming that they arise as translates of a common encoder. The [combined transition-space test](flag_extension.md) excludes every purification of this particular five-site marginal.

## Latin permutation errors with arbitrary purification

In the fixed Pandya construction, it suffices that the error basis on A contain **three permutation matrices with disjoint supports**. This includes every shift-and-multiply error basis using an arbitrary Latin square and a complex Hadamard at each shift, provided that each Hadamard has a constant row. It allows arbitrary orthonormal flags on B whenever an eight-party purification is sought. Here only the implication from an AME purification is used; other flag choices need not themselves give flat four-site marginals.

Indeed, in such a purification the span of the three A transition spaces must have dimension at most 33 for every pair of flags: the corresponding C transition span has dimension at least three, and the spans are orthogonal under the nondegenerate trace pairing. [Lower bound for minimum-rank outcomes](two-site-outcomes.md#cases-of-minimum-rank)

Multiply all three permutation errors on the left by the inverse of the first. Their transition-space dimensions are unchanged, since this is a common single-site unitary on the physical tensor. The resulting errors are the identity and two derangements p,q, with relative permutation $p^{-1}q$ also a derangement. Using the [full transition map](flag_extension.py), the [finite check](flag_latin.py) computes the rank for all 265 derangements at each of the 12 ordered placements of the logical and translated legs. Exactly 13 give rank at most 33 modulo 97. For no two distinct members of this set does their relative permutation also lie in the set. Thus every such triple has a pair of rank at least 34 over the complex numbers, excluding the purification. Run `python3 -B flag_latin.py` in the problem directory.
