# Completing the finite pencil test at the six forced nodes

On the dense strict chart used in the [polar discriminant theorem](polar-discriminant.md), the exceptional first measurements can also be enumerated. Each of the six forced nodes contributes one real two-by-two eigenvalue problem. Both initiating parties use the same eigenvalues. Together with the fourteen residual candidates this gives at most **26 labeled candidates**. Given failure of one-way discrimination, any successful quaternionic pencil split can be replaced by a successful split on this list. Each successful split gives a finite protocol with at most three messages. General first instruments remain outside the test.

## The missing overlap at a node

Left-normalize by the encoding of label $i$. In the real exterior representation write $I,T,S$ for the encodings of labels $i,j,k$. At a forced node the axis $w$ lies in a signed eigenspace $E$ of $T$. Multiply the special-unitary lift of label $j$ by $i$ if necessary, changing the sign of its exterior rotation and making $E$ its fixed space. This rephasing preserves the physical discrimination problem. Write $U$ for this relative unitary. The simple relative spectrum and the generic exclusion of a common signed axis ensure that $E$ has real dimension two and $v=S^Tw$ is nonparallel to $w$. The input projector $P$ represents the oriented plane $L=\operatorname{span}(w,v)$. Either orientation gives the same continuation verdict.

The two overlaps involving label $k$ vanish by the [nonparallel phase argument](pencil-reduction.md). The remaining overlap vanishes precisely when
$$
 (\Pi_E S^T|_E)w=\lambda w
$$
for some real scalar $\lambda$. Here $\Pi_E$ denotes orthogonal projection.

Indeed $U$ and $P$ commute with the quaternionic structure given by $w$. Thus $\operatorname{tr}(PU)$ is real. Put $H=(U+U^*)/2$. Since $U$ is traceless, vanishing of the overlap is equivalent to $\operatorname{tr}((2P-I)H)=0$. Choose a special-unitary eigenbasis ordering the eigenvalues as $a,\bar a,-a,-\bar a$. This ordering follows from the paired eigenvalues and determinant one, and simplicity ensures $\Re a\ne0$. In this basis $H=(\Re a)\operatorname{diag}(1,1,-1,-1)$. Under the differential of the exterior-square action, $iH$ acts only on the real plane represented by the conjugate Hodge pair $e_{12},e_{34}$. This is exactly $E$. On that plane it is a nonzero multiple of the quarter turn. Likewise, in a basis adapted to $P$, the image of $i(2P-I)$ is a nonzero multiple of the quarter turn supported on $L$. The Lie algebra isomorphism preserves the trace inner products up to positive scale: both are invariant forms on the compact simple Lie algebra $\mathfrak{su}(4)$, hence multiples of its negative Killing form. Orthogonality of the two quarter turns is orthogonality of their oriented bivectors. Since $w\in E$, the pairing of $w\wedge v$ with an area bivector of $E$ vanishes exactly when the component of $v$ in $E$ is proportional to $w$. This proves the test.

The node discriminants are nonzero on the [generic locus](pencil-reduction.md). A positive discriminant gives two eigenlines and a negative one gives none. After exchanging the parties and normalizing the same label, the two relative rotations are simultaneously conjugate to $T^T,S^T$. The same signed space $E$ then gives the transpose compression and the same characteristic polynomial. The two sides must evaluate their respective eigenlines. At each real line compute the score from $L$ by the original support-sum test. This treats all pair-parallel possibilities on the generic locus, since a third nonparallel pull forces the coefficient of that pull to vanish in the pencil relation.

Consequently the [four-signature count](polar-discriminant.md) can be augmented by the node successes, or computed on the direct product of the residual algebra with the six quadratic eigenvalue algebras. On each real node factor one may use as signed score the squared norm of the sum of the three output directions minus one. Clearing its positive denominator gives the same signs. Explicitly for any eigenvector $w$, put $J=vw^T-wv^T$. The numerator is
$$
 \left\|\sum_l R_l J R_l^T w\right\|^2-\|w\|^2\|w\wedge v\|^2
$$
in the normalized frame. An eigenvector can be selected by linear algebra in each field factor. The complex factors have zero contribution to the signatures. The resulting dimension is 26 even if numerical eigenvalues coincide between different labeled factors. If one-way discrimination fails, equality at threshold is excluded and the sign formula counts the union of the two initiating directions. Whether this combined count must be positive on every remaining generic input is open.

## Why the node terms matter

[check_zero_count.py](check_zero_count.py) verifies two exact examples with zero successful residual candidates. The frames are products of two real rational Householder reflections. Their chart phases are algebraic; the checker verifies unitarity and all three original Hilbert–Schmidt overlaps before using the rotations.

| Real part of chart phase | Real residual values | Successful residual values on either side | Certified squared score at an Alice-first node |
| --- | ---: | ---: | ---: |
| $51164507/107033232$ | 2 | 0 | below 0.99 |
| $-133/320$ | 0 | 0 | below 0.60 |

In both cases the residual polynomial has degree fourteen and is squarefree. The first Sturm count gives two simple real roots below $-1$; both have supercritical scores in both directions. The second Sturm count gives zero real roots on the entire line. For each input a rational sign bracket finds a real compression eigenline at a forced node. The verifier also brackets the missing overlap directly and bounds the squared score throughout the bracket, whose nonzero area excludes parallelity of the third pull. Thus both inputs have one-copy protocols without auxiliary entanglement. These examples refute unconditional positivity of the residual count. They leave the combined test and unrestricted question open. The new node reduction is a written proof with exact Python examples; it is outside the current Lean verification.

The [real normalization](real-pencil-components.md) further reduces the generic search and determines the one-way status of both examples.
