# A projective first measurement with a third message

The [exact chart triple](../README.md) admits a protocol that begins with a binary rank-two projective measurement and ends at Bob after three classical messages. This is the same triple for which the [one-reply obstruction](../check_projective.py) excludes perfect discrimination by a projective first measurement followed by one reply. The additional message comes from Alice.

Run `python3 check_continuation.py` in this directory. The checker uses the standard library, the chart's rational unitary enclosures, the [certified projection](projection.md), and the [Bob seed](continuation_seed.json). The seeds only locate solutions. Interval inequalities certify their existence and positivity. The same checks apply to every normalized Hilbert–Schmidt-orthogonal unitary triple within $10^{-15}$ of the exact fixture in each real and imaginary coordinate.

## Protocol

1. Alice measures the two projectors in the projection certificate, transposed in the encoding convention, and sends the branch.
2. Bob measures ten effects for that branch and sends the outcome. In the first branch all ten effects have rank two. In the second, nine have rank two and one has rank one.
3. On a rank-two outcome, two of the conditional states are product states with orthogonal Alice factors. Alice measures that basis and sends the outcome. At most two labels remain. The product state's Bob vector is orthogonal to the other label's conditional Bob vector because the pre-measurement states were orthogonal. Bob reads the label. On the rank-one outcome, one label has already been excluded and the two conditional Alice vectors are orthogonal. Alice reads their label and sends it to Bob.

## Certificate

Write $A$ for the graph frame of the selected Alice plane, $G=A^*A$ for its Gram matrix, and $T_i=U_iA$. A Bob effect $B$ preserves the conditional orthogonality of labels $i,j$ when
$$
\operatorname{tr}(B T_j\operatorname{adj}(G)T_i^*)=0 .
$$
The positive factor $\det G$ has been omitted from the denominator.

For a rank-two Bob effect choose two labels $i,j$ and a direction $h=(1,z)^T$. Choose $h'=(-\overline{(Gh)_2},\overline{(Gh)_1})^T$, so $h^*Gh'=0$. The effect annihilates $T_i h$ and $T_j h'$. In orthonormal coordinates on the Alice plane these two killed directions are perpendicular. The corresponding surviving Alice directions are perpendicular as well, and the checker verifies that all three labels survive.

The kernel specified by these two vectors has dimension two by a certified nonzero minor. The checker uses the adjugate of that minor to form a polynomial frame $N$ for its orthogonal complement. A candidate effect has the form $N H N^*$ with $H$ a Hermitian two-by-two matrix. The two overlaps involving the third label are four real homogeneous equations in the four real coordinates of $H$. The checker proves a zero of their determinant by varying one real coordinate of $z$. Three of the equations and trace normalization then determine a positive definite $H$. The certified independence of these three equations and the vanishing determinant enforce the fourth equation. The designated pair already has zero overlap on Alice.

For the rank-one atom, a polynomial frame for the kernel of $T_i^*$ parametrizes a Bob ray that excludes label $i$. The checker certifies a root of the two real overlap equations for the surviving pair and verifies both survive.

On either Alice branch the six real overlap constraints on Bob effects have rank six. The ten trace-one atoms are independent in their ten-dimensional kernel. A ten-coordinate minor gives strictly positive weights whose combination is $I_4/4$. Since the scalar identity already satisfies the overlaps, independence in the kernel guarantees all omitted completeness coordinates. Multiplying the weights by four gives Bob's effects. Every root, rank check, and positivity bound uses rational interval arithmetic.
