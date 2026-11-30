# Classification and discrimination of isoclinic qubit–ququart branches

Let $T_i:\mathbb C^2\to\mathbb C^4$, $i=0,1,2$, be isometries
with $\operatorname{tr}(T_i^\dagger T_j)=0$ for $i\ne j$.
The normalized bipartite states have coefficient matrices $T_i/\sqrt2$.
Write $P_i=T_iT_i^\dagger$, and suppose the three Bob support planes
are pairwise isoclinic:

$$
 P_iP_jP_i=\lambda_{ij}P_i,
 \qquad \lambda_{ij}=\tfrac12\operatorname{tr}(P_iP_j)\in[0,1].
$$

Put

$$
 B=\operatorname{tr}(P_0P_1P_2),\qquad
 K=P_0P_1P_2P_0,\qquad
 \beta=\left\|P_0+P_1+P_2\right\|_{\rm op}.
$$

**Classification.** A common antiunitary $\Theta$, with
$\Theta^2=-I$, preserves all three support planes exactly when
$\operatorname{Im}B=0$. After independent physically irrelevant
label phases, the three isometries then intertwine one input qubit
antiunitary with $\Theta$. Otherwise the branch is equivalent to
three distinct Bell payloads with Bob-local pure qubit tags.

**Operational criterion.** Within this isoclinic class, perfect PPT
discrimination is possible exactly when $\beta\le2$. Exact LOCC
discrimination with almost-sure finite termination is possible exactly when

$$
 \operatorname{Im}B=0\quad\text{and}\quad\beta\le2.
$$

Whenever this LOCC condition holds, at most two classical messages suffice;
at $\beta=2$, one message from Alice to Bob suffices. The [qubit closure theorem](qubit-closure.md) gives a strict error gap over unrestricted LOCC when the exact criterion fails. The statements follow from the explicit
classification and the existing branch theorems linked below.

## Normal forms, including the isometry phases

First suppose all $\lambda_{ij}$ lie strictly between zero and one.
Choose output coordinates and independent orthonormal frames for the
three planes so that

$$
 F_0=\binom I0,\qquad
 F_1=\binom{cI}{sI},\qquad
 F_2=\binom{dI}{eU},
$$

where $c,s,d,e>0$, $c^2+s^2=d^2+e^2=1$, and $U\in U(2)$.
For example, the projection of the second frame onto the first plane is
$c$ times a unitary; a frame change removes that unitary, and an
output unitary on the complementary plane removes the remaining lower
unitary. The same argument makes the top part of the third frame $dI$,
leaving its lower unitary $U$.

The final isoclinicity condition says that

$$
 (cdI+seU)^\dagger(cdI+seU)
 =(c^2d^2+s^2e^2)I+cdse(U+U^\dagger)
$$

is scalar. Thus $U+U^\dagger$ is scalar. The eigenvalues of a
unitary with scalar Hermitian part either coincide, making
$U=e^{i\theta}I$, or are the distinct conjugate pair
$e^{i\theta},e^{-i\theta}$, making $U\in SU(2)$.

In the latter case every displayed frame intertwines
$J=(iY)\mathcal K$ on the input qubit and
$\Theta=J\oplus J$ on the output; here $\mathcal K$ is
coordinate conjugation. The actual isometries are $T_i=F_iR_i$ with
$R_i\in U(2)$. Choose $\alpha_i$ with
$e^{2i\alpha_i}=\det R_i$. Then
$e^{-i\alpha_i}R_i\in SU(2)$, so the rephased actual isometries
also intertwine these same antiunitaries. This reconstructs the necessary
frame phases and proves the quaternionic encoding assertion, rather than
only a statement about the support geometry.

If $U=e^{i\theta}I$, the displayed frames instead have the form
$F_i=t_i\otimes I$, with

$$
 t_0=(1,0)^T,\quad t_1=(c,s)^T,\quad
 t_2=(d,e e^{i\theta})^T.
$$

Consequently the actual frames are $T_i=t_i\otimes R_i$, which are
maximally entangled qubit payloads with local tags. Their orthogonality
conditions are exactly

$$
 \langle t_i,t_j\rangle\operatorname{tr}(R_i^\dagger R_j)=0.
$$

When $\theta=0$ or $\pi$, the tags are real in this basis and
the frames are quaternionic too.

If any $\lambda_{ij}=0$, normalize those two planes to the top and
bottom coordinate planes. The third has frame $(dI,eU)^T$; an output
unitary on the bottom plane removes $U$. If any
$\lambda_{ij}=1$, the two planes coincide, and the same normalization
applies to their common plane and the third. Endpoints $d=0$ or
$e=0$ are harmless. Thus every boundary case has a real-tag normal
form and belongs to both geometric classes. The frame-phase reconstruction
above applies unchanged.

## Exact recognition from the support projections

In the interior normal form, the restriction of $K$ to the first
plane is

$$
 K|_{\operatorname{ran}P_0}=cd(cdI+seU).
$$

For non-scalar $U\in SU(2)$, this is non-scalar and its trace is
real. For scalar $U$, it is scalar and its trace is nonreal exactly
when the scalar is nonreal. In the boundary cases $K$ is scalar as
well: an orthogonal pair makes it zero, and an equal pair reduces it to
an isoclinic two-projection compression. Hence the complete test is:

| Intrinsic test | Geometry |
|---|---|
| $K\ne(B/2)P_0$ | Quaternionic; not local-tag |
| $K=(B/2)P_0$, $B\notin\mathbb R$ | Local-tag; not quaternionic |
| $K=(B/2)P_0$, $B\in\mathbb R$ | Both |

The impossibility of a common antiunitary when $B$ is nonreal also
has a direct proof: an antiunitary fixing the three projections conjugates
the trace of their product, so that trace must be real. A local-tag
geometry necessarily has scalar $K$, proving the exclusivity in the
first row.

For a recognized quaternionic branch, the Gram-phase test in
[spin-completion.md](spin-completion.md) is another way to reconstruct
the symmetry using only the $2\times2$ overlaps.

## What the two types imply operationally

In quaternionic coordinates write
$P_i=(I+n_i\cdot\Gamma)/2$, with unit $n_i\in\mathbb R^5$,
and put $\eta=\|\sum_i n_i\|$. Then

$$
 \operatorname{spec}\Bigl(\sum_iP_i\Bigr)
 =\left\{\frac{3+\eta}{2},\frac{3+\eta}{2},
           \frac{3-\eta}{2},\frac{3-\eta}{2}\right\},
 \qquad \beta=\frac{3+\eta}{2}.
$$

The [quaternionic completion theorem](spin-completion.md) identifies
$\eta\le1$, or equivalently $\beta\le2$, with perfect PPT,
SEP and exact LOCC discrimination, and supplies the two-message protocol.
For $\beta>2$, even limits of PPT measurements have a strict gap.

In the genuinely nonquaternionic tag case, every pair of tag overlaps is
nonzero: a zero overlap, an equal tag, or any boundary isoclinicity would
make $B$ real. Thus the three payload unitaries are pairwise
Hilbert–Schmidt orthogonal. Normalize one to identity; the other two are
phased Pauli matrices along orthogonal axes. Common payload coordinates
and label phases therefore give three standard Bell states.

Write $r_i$ for their tag Bloch vectors. Here

$$
 B=2\operatorname{tr}(|t_0\rangle\langle t_0|
                     |t_1\rangle\langle t_1|
                     |t_2\rangle\langle t_2|),\qquad
 \operatorname{Im}B=\tfrac12 r_0\cdot(r_1\times r_2),
 \qquad \beta=\frac{3+\|\sum_i r_i\|}{2}.
$$

Nonreal $B$ therefore makes the three Bloch vectors linearly
independent. Their convex hull cannot contain zero. The
[Bell-tag theorem](bell-tags.md) excludes exact almost-sure finitely
terminating LOCC on every genuinely nonquaternionic branch, even when
$\beta<2$.

The [tagged PPT theorem](tagged-ppt.md) gives perfect PPT discrimination
exactly when $\beta\le2$. At $\beta=2$, nonreal $B$
excludes all degenerate boundary configurations, so that theorem also
gives a strict SEP gap. In the strict interior $\beta<2$, the general
SEP classification remains open; known examples have a strict SEP gap.
The [closure argument](qubit-closure.md) extends the LOCC obstruction to limits. The strict interior also includes [perfectly separable examples](tagged-ppt.md).

## Both column branches of an original ququart projection

Suppose the original encodings are $U_i$ and Alice's rank-two
projector is orthogonality preserving. Its first branch has support
projections $P_i=U_iPU_i^\dagger$; its complementary branch has
$Q_i=I-P_i$. Both have probability $1/2$ on every label.

The complements of pairwise isoclinic rank-two planes are pairwise isoclinic with
the same $\lambda_{ij}$. For example, the two off-diagonal blocks
of an isoclinic projection have product
$\lambda_{ij}(1-\lambda_{ij})I$, forcing its other diagonal block
to be $(1-\lambda_{ij})I$; the endpoints follow directly. Moreover,

$$
 \operatorname{tr}(Q_0Q_1Q_2)
 =-2+2(\lambda_{01}+\lambda_{02}+\lambda_{12})-B.
$$

Their imaginary recognition invariants are opposite, so both branches
are quaternionic or both are genuinely nonquaternionic. In the former
case the same output antiunitary preserves the planes and their
complements. The input frame phases may be chosen separately after each
classical outcome. The displayed double spectrum, together with
$\sum_iQ_i=3I-\sum_iP_i$, gives the same $\beta$ and the same
threshold on both branches.

Thus an OP isoclinic first projection admits an exact terminating LOCC
continuation precisely when its branch invariant is real and
$\beta\le2$. In that case the original problem has a protocol with
at most three messages using this first measurement. In the nonreal case
both branches forbid such a continuation. This is a statement about the
specified first measurement; the original triple may admit a different
successful protocol.
