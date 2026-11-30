# A quaternionic first split for every remaining simple irreducible triple

Every simple irreducible orthogonal triple admits an
orthogonality-preserving rank-two projective first measurement for which
the three conditional Bob support planes share a quaternionic structure.
The complementary outcome shares that structure too. This is a reduction
of the conditional ensembles; it does not assert that their support sums
are subcritical or that the conditional ensembles are distinguishable.

The proof first treats the strict chart. This is the one in [feedback-chart/instance.py](feedback-chart/instance.py):
write

$$
 W=\operatorname{diag}(1,-1,w,-w),\qquad
 V=R\operatorname{diag}(1,-1,t,-t)R^\dagger,
$$

where the real contrasts $a,b,c,d$ of $|R_{ij}|^2$ give

$$
 q=\frac{c^2+d^2-a^2-b^2}{2(ab-cd)},\quad
 t=q\pm i\sqrt{1-q^2},\quad
 \bar w=-\frac{a+bt}{c+dt}.
$$

Require $ab-cd\ne0$, $-1<q<1$, and $c+dt\ne0$.
Both square-root sheets are included. The argument below proves density
throughout this entire strict chart, including disconnected feasible
regions. The final section uses the separate spectral density theorem to extend the reduction to all remaining simple irreducible inputs.

## Geometry and trace orthogonality

After rephasing to special unitaries, the real exterior-square action is
$SU(4)\to SO(6)$. Use a real orthonormal basis of the fixed space of
conjugate Hodge star on $\Lambda^2\mathbb C^4$. An oriented real plane
$L=\operatorname{span}(u,v)$ represents a complex two-plane through the
Plücker vector $(u+iv)/\sqrt2$. A unit real vector $z\in S^5$
represents a quaternionic structure; the complex plane is invariant under
that structure precisely when $z\in L$.

Let $A_i\in SO(6)$ be the three gate actions, with $A_0=I$.
For real coefficients $p_i$, a nonzero kernel vector $z$ of

$$
 \sum_i p_iA_i^T
$$

gives pulled vectors $z_i=A_i^Tz$ in a real plane. Suppose these
vectors are pairwise nonparallel. Let $P$ represent their oriented plane.
All three output planes $U_i\operatorname{ran}P$ are invariant under
the quaternionic structure represented by $z$.

In coordinates $e_1,\ldots,e_4$, a Hodge-fixed bivector has the six upper-triangular entries $(a,b,c,\bar c,-\bar b,\bar a)$. Its skew matrix followed by conjugation squares to $-(|a|^2+|b|^2+|c|^2)I$; normalize this scalar to $-1$. In a special-unitary basis adapted to the complex plane of the Plücker vector $\omega=(u+iv)/\sqrt2$, the plane and its complement are represented by $\omega$ and its conjugate Hodge dual. A real unit vector in $L$ is a combination of these two bivectors with coefficients $e^{i\phi}/\sqrt2,e^{-i\phi}/\sqrt2$. Its antiunitary therefore has two standard skew qubit blocks multiplied by reciprocal phases. Conversely preservation of the plane forces block diagonality, which places the real vector in $L$.

Write $C,C'$ for the standard input qubit antiunitaries on these two blocks. Pulling the output antiunitary back by $U_i$ gives $\zeta_i C$ and $\bar\zeta_i C'$ on the blocks; the two phases are reciprocal since the determinant of the basis change and gates is one. Multiplying the first restricted isometry by a square root $a_i$ of $\zeta_i$ makes it intertwine the standard antiunitaries, since $\bar a_i\zeta_i=a_i$. Use $\bar a_i$ on the other block. The overlap traces in these rephased frames are real. Undoing the phases, the full trace-zero equation reads $e^{i\theta}r+e^{-i\theta}s=0$ with $r,s$ real and $e^{2i\theta}=\zeta_j/\zeta_i$ up to conjugation. Nonparallel pulls give $\sin(2\theta)\ne0$.
The two real unknowns must both vanish. Thus both projective outcomes
preserve all three pairwise orthogonalities.

## Generic existence of a nonparallel pencil kernel

Assume the following generic conditions:

1. Each relative gate has simple spectrum.
2. Each of the six compressed discriminants defined below is nonzero.
3. $A_1,A_2$ have no common signed eigenvector:
   $A_1z=s_1z,\ A_2z=s_2z$ with $s_1,s_2\in\{1,-1\}$.

A traceless special-unitary relative gate has paired eigenvalues
$\{a,-a,b,-b\}$, where $ab=\pm1$. Its exterior-square action has
eigenvalues

$$
 1,1,-1,-1,e^{i\phi},e^{-i\phi},\qquad \phi\notin\{0,\pi\}.
$$

Consequently, the pencil $M(p)=\sum_i p_iA_i$ has six forced
corank-two singularities in $\mathbb{RP}^2$:

$$
 [1:\pm1:0],\quad [1:0:\pm1],\quad [0:1:\pm1].
$$

There are no other singularities on the three coordinate lines. At a
forced node, left-normalize by the appropriate gate and let $E$ be the
orthogonal projection onto the corresponding signed eigenspace. The
Schur complement of the invertible four-dimensional block has first-order
part $xI_2+yB$, where $B$ is the compression of the third relative
rotation to that eigenspace. Its discriminant is

$$
 \Delta=2\operatorname{tr}((EBE)^2)-\operatorname{tr}(EB)^2.
$$

If $\Delta>0$, real singular arcs leave the node, providing additional
singular points. If $\Delta<0$, the node is isolated. The invertible
matrix loop around a sufficiently small circle is homotopic to the
inclusion of $xI_2+yJ$, where $J^2=-I_2$. Its winding is odd in
$GL_2^+(\mathbb R)$, so it represents the nontrivial element of
$\pi_1(SO(6))=\mathbb Z/2$.

Suppose there were no additional real singularities. Every forced node
would be isolated. The pencil defines a bundle morphism
$\epsilon^6\to6\gamma$ on $\mathbb{RP}^2$, where $\gamma$
is the tautological real line bundle. It trivializes $6\gamma$ away
from six disks. The sum of the six boundary clutching classes would be
zero, whereas

$$
 w_2(6\gamma)=\binom62a^2=a^2\ne0.
$$

Here the local parity is the obstruction to extending an oriented frame across each disk. The sum of those parities evaluates the second Stiefel–Whitney class on the mod-two fundamental class of the projective plane. The nonzero Whitney class contradicts six odd local parities. [Milnor and Stasheff, *Characteristic Classes*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/milnor-stasheff2.pdf) There must therefore be an additional real singular
point. All three of its coordinates are nonzero. At such a point,
parallelity of any pair of pulled vectors forces all three parallel;
that would give a common signed eigenvector, excluded by condition 3.
It follows that this additional point gives the required nonparallel
kernel and hence the OP quaternionic reduction.

## Exact density certificate on both sheets

For a relative rotation $A$, put $c=\operatorname{tr}(A)/2$.
Its signed eigenspace projector is the rational matrix

$$
 E_s=\frac{(I+sA)(A^2-2cA+I)}{4(1-sc)},\qquad s=\pm1.
$$

The three relative spectral conditions are $c\ne\pm1$. For each
of the three pairs and each sign, use this projector to compute the
discriminant above. Finally, for all four sign pairs require

$$
 \det\!\left[(A_1-s_1I)^T(A_1-s_1I)
             +(A_2-s_2I)^T(A_2-s_2I)\right]\ne0.
$$

Over the real numbers this last matrix is positive semidefinite, and its
kernel is precisely the common signed eigenspace. These are therefore
exact tests for the stated generic conditions.

Parameterize the chart frame $R$ by real Cayley coordinates. All its
entries are Gaussian rational functions in sixteen real variables. The
chart phases belong to the quadratic extension generated by
$s^2=q^2-1$. The spin actions require no further radicals:

$$
 A_W=\bar w\,\Lambda^2W,\qquad
 A_V=\bar t\,\Lambda^2V
$$

in the fixed-Hodge basis. Take the product of all generic tests, then its
norm over **both quadratic sheets** and constant complex conjugation.
After clearing denominators this is one real rational-function numerator
in the Cayley variables. One nonzero specialization proves that its zero
set has empty interior on every open feasible region, regardless of the
number of connected components. Cayley frames are themselves dense in
$U(4)$, so the conclusion covers the entire strict chart.

[check_pencil_reduction.py](check_pencil_reduction.py) supplies that
specialization using the exact canonical frame in
[feedback-chart/instance.py](feedback-chart/instance.py). It uses only
integer arithmetic modulo the prime $1{,}000{,}000{,}007$, evaluating
both quadratic roots in $\mathbb F_{p^2}$. It verifies the rotation
identities, the signed projector identities and all sixteen factors on
each sheet. Their rational norm has nonzero residue **361780179**.
All rational denominators used by the specialization are checked nonzero.
Consequently the corresponding characteristic-zero norm is nonzero.
Modular values certify nonvanishing only; no signs are inferred from them.

The generic reduction is therefore dense throughout the strict chart.
Choose a convergent sequence of generic frames and pass to a subsequence
of their rank-two projectors and unit quaternionic structures. Compactness
gives limits, and OP and invariance are closed matrix identities. This
extends the reduction to every strict-chart point, although nonparallelity
of the auxiliary pulled vectors need not survive the limit.

Run:

```sh
python3 check_pencil_reduction.py
```

The modular check establishes nonvanishing of the generic factors. Subcriticality requires a separate argument.


## Which original inputs this reduces

The [spectral density theorem](spectral-reduction.md) proves that the strict chart is dense in the simple, irreducible locus of orthogonal triples. The output property just proved is closed: choose a convergent subsequence of the input projections and output antiunitaries and pass to the limit in the orthogonality and plane-invariance identities. Consequently **every simple irreducible triple**, including chart boundary points, admits such a split. Every original triple outside this locus already has a finite protocol by the earlier structural results. This conclusion uses density and compactness in addition to the modular checker.

For any input in the remaining locus the positive question can therefore be sharpened. Put $Q_i=U_i P U_i^*$ for a candidate input plane. The established feasible system is
$$
 P=P^*=P^2,\quad \operatorname{tr}P=2,\quad
 \operatorname{tr}(P U_i^*U_j)=0\ (i<j),\quad
 J^T=-J,\quad J^*J=I,\quad J\bar Q_i J^*=Q_i .
$$
The last equations say that all three output planes are invariant under $J$ followed by complex conjugation. To obtain a universal protocol from this reduction one still needs a solution satisfying **one more matrix inequality**,
$$
 \sum_i Q_i\preceq 2I .
$$
For a given feasible $(P,J)$ this condition is both necessary and sufficient for continuation on both branches by the [quaternionic threshold](spin-completion.md). The complementary planes give the same threshold. Failure for every such split would exclude this strategy; higher-rank starts and different reductions would still require investigation. A [certified example](feedback-chart/pencil/) satisfies the inequality strictly, and an optional numerical sampler evaluates other chart inputs. A finite sample supplies no universal inequality.
