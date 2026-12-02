# Three messages on a continuous family of primitive ququart triples

Every interior input with $0<|t|<1$ in the interpolation below is primitive and irreducible. The entire interpolation has a three-message protocol in
either initiating direction. Each direction uses a fixed first projector
throughout its interpolation. Bob's continuation may depend on the
parameter.

Run `python3 check_spin_interpolation.py` from this problem folder.
The checker uses exact rational quaternion arithmetic and loads the canonical
encodings from [spin-fixture.py](spin-fixture.py).

## Interpolation and first split

Let $E_0,O_0$ be the diagonal and off-diagonal parts of the canonical $V$.
They satisfy $E_0^*E_0=eI$, $O_0^*O_0=oI$, where $e=25/338$, $o=313/338$,
and $E_0^*O_0+O_0^*E_0=0$. Both parts are separately Hilbert–Schmidt
orthogonal to $I,W$. Thus
$$
V(t)=t E_0/\sqrt e+\sqrt{1-t^2}\, O_0/\sqrt o,\qquad -1\le t\le1
$$
is an orthogonal unitary encoding along the entire fiber. The same
statements hold for the adjoint encodings used to exchange parties.

Put $F=(O_0+O_0^*)/2$. This nonzero traceless Hermitian quaternionic
matrix has $F^2=\|F\|^2 I$ and commutes with both $E_0$ and $O_0$, as
checked exactly. Write $f=F/\|F\|$, $S=\operatorname{Ad}_W$ and
$R=\operatorname{Ad}_{V(t)}$ on the five-dimensional quaternionic
Hermitian Clifford space. Thus $Rf=f$ throughout the fiber.
The fixed scalar $c=\langle f,S^Tf\rangle=-7873/9025$ lies strictly
between $-1$ and $1$. Let $L$ be the oriented real plane spanned by
$f,S^Tf$, with
$$
g=\frac{S^Tf-cf}{\sqrt{1-c^2}}.
$$
In the Clifford representation the first projection is
$P=(I+i f g)/2$, where $f,g$ denote the corresponding matrices in this
expression. Its complement has the opposite orientation.

The three pulled axes for the output axis $f$ are $f,S^Tf,f$. The
[quaternionic pencil geometry](pencil-reduction.md)
gives one common output quaternionic structure and proves trace splitting
for the two nonparallel pairs. For the parallel pair $I,V(t)$, the
traceless projector involution $i f g$ anticommutes with $f$, which
commutes with $V(t)$. Conjugating inside the trace by $f$ therefore
shows $\operatorname{tr}(ifg V(t))=0$. Both first outcomes preserve
orthogonality for all $t$.

## Exact score

Let $J_L f=g$ be the quarter-turn on $L$. The three output Clifford
directions are $J_L f$, $S J_L S^T f$ and $R J_L f$. In their sum,
$S J_L S^T f=(cf-Sf)/\sqrt{1-c^2}$ and $R f=f$. Hence the squared score is
$$
\frac{\|S^Tf+RS^Tf-Sf-cf\|^2}{1-c^2}.
$$
The checker computes the numerator on the unnormalized $F$ by writing its
matrix as $M_0+t^2M_1+t\sqrt{1-t^2}M_2/\sqrt{eo}$. Both cross inner
products $\langle M_0,M_2\rangle$ and $\langle M_1,M_2\rangle$ vanish.
The remaining scalar coefficients give exactly
$$
\text{Alice first:}\quad 1-\frac{7560}{22223}(1-t^2),\qquad
\text{Bob first:}\quad 1-\frac{81720}{155561}(1-t^2).
$$
Complementing the first projector negates all three output directions
and leaves the score unchanged. The
[quaternionic continuation theorem](spin-completion.md)
then gives a two-message continuation after the first outcome, including
both interpolation endpoints. The certificate concerns this family; other primitive interpolations can have different scores.

## Which inputs require feedback?

Let $x=t^2$ and let $x_*$ be the unique positive root of
$$
 8900733614686546400+12714549086441349360x-25327238428240207209x^2=0 .
$$
For $|t|<\sqrt{x_*}$ neither direction can distinguish the triple with one message; at and above $\sqrt{x_*}\approx0.945923$, either direction can. Thus an interval of primitive inputs requires feedback and admits an exact protocol with at most three messages. The unrestricted minimum on that interval is between two and three.

Here are the details of the calculation. For the ordinary input quaternionic structure, $W$ forces the allowed traceless Hermitian direction $Y$ to be off-diagonal. When $|t|<1$ the other two real orthogonality conditions depend only on $O_0,W^*O_0$ because their diagonal counterparts have zero trace against $Y$. The resulting space has real dimension two, verified by exact row reduction. Put $Z=Y+WYW^*$. The threshold excess on this space is $\|Z\|^2+2\langle Z,V(t)YV(t)^*\rangle$. The cross term through $E_0YO_0^*+O_0YE_0^*$ is diagonal and $Z$ is off-diagonal. Thus the restricted form has matrix $(1-x)A+xH$, the convex mixture of the endpoint restrictions in the same fixed basis. Its determinant is a positive rational multiple of the displayed quadratic in both directions. The first diagonal entry is strictly positive at both endpoints. The quadratic is positive at zero and negative at one, with negative leading coefficient and one root of each sign. Below $x_*$ the form is positive definite, at $x_*$ singular, and above it indefinite. The [one-way criterion for quaternionic input](spin-branch.md#the-one-way-spectral-test) identifies the availability of a hollow ray with a nonzero isotropic vector for this form. At $|t|=1$ the actual orthogonality space contains the limiting two-space, so the conclusion still holds. Where one way fails, compactness of one-way measurements gives a strict error gap against their limits for each fixed input.

The *specified* fixed first split requires both further messages for $|t|<1$ when its first outcome is communicated. Its score is strictly below one, so the conditional ensemble has no Alice-first one-way continuation. A Bob-first one-way readout would need Bob effects refinable to rays killing a label, since Alice has only a qubit. Averaging with the common output Kramers conjugation would give a positive dependence summing its three support directions to zero, as in the [reply lower bound](spin-completion.md). In fact these directions are linearly independent. The checker forms their real three-by-three Gram matrix: the first two are fixed, and their inner products with the third are affine in $x$ (the diagonal cross term vanishes). All three diagonal entries equal one. It proves strict positive definiteness at both endpoints by principal minors and hence everywhere by convexity. This restricted lower bound leaves other first measurements available.

## Primitivity of the interior

For $0<|t|<1$ every complex entry of $V(t)$ is nonzero, while $W$ has distinct eigenvalues. A reducing subspace for $W$ would have to be a coordinate subspace, which $V(t)$ cannot preserve. A permuted system of two planes would give a nontrivial sign intertwiner for $W,V(t)$ as in the [imprimitive classification](imprimitive-coverage.md). If it commutes with $W$ it is diagonal. All entries of $V(t)$ are nonzero, precluding anticommutation and forcing any diagonal commuter to be scalar. If it anticommutes with $W$, it exchanges the corresponding top and bottom eigenlines with individual phases. Such a swap cannot preserve $V(t)$ up to sign, since the top-right and bottom-left blocks have unequal first-entry moduli ($408^2+229^2\ne408^2+59^2$).

A permuted four-line system would make both gates monomial in a common basis. The spectrum of $W$ is $\{\pm g,\pm\bar g\}$ with $g=(3+4i)/5$. It contains no eigenvalue quotient of primitive order three or four: the real parts of the nonreal quotients are $\pm7/25$. Thus the permutation of $W$ on those lines has only cycles of length one or two, and $W^2$ fixes each line. Its eigenspace for $g^2$ (coordinate indices 0 and 2) is then spanned by two of those lines. Write $P_0$ for that eigenspace projector. The squared Frobenius norm $\|P_0 V(t)P_0\|_F^2$ would count how many of the two lines are mapped back into the same plane and would be an integer. In the actual block data it is
$$
 t^2 + (1-t^2)\frac{194425}{112993},
$$
strictly between one and two. This rules out the remaining imprimitive case. At $t=0$ the triple is block-exchanging and at $|t|=1$ it is block-preserving.

## A normal form for the larger quaternionic question

There is also a reduction that applies to *all* primitive quaternionic triples with simple relative spectra. Use the quaternionic conjugation rotations $R_i\in SO(5)$ from the score calculation. For each pair choose a unit input axis $f_{ij}$ fixed by $R_i^T R_j$. Its fixed space is one-dimensional: the traceless $Sp(2)$ relative gate has eigenvalues $\{a,\bar a,-a,-\bar a\}$, and the [real exterior action](pencil-reduction.md) has two fixed axes in six dimensions, one being the common quaternionic structure removed in $SO(5)$. Put $h_{ij}=R_i f_{ij}=R_j f_{ij}$. Any two pairs share a label, whose rotation preserves their inner product. Hence the triples of input and output axes have identical Gram matrices. Align the three output axes with the input axes by an orientation-preserving orthogonal transformation, extending the isometry on their span using its nonempty orthogonal complement. This common output change lifts through $\mathrm{Spin}(5)=Sp(2)$.

In the aligned frame every gate fixes its two incident axes. If two axes were parallel all three gates would fix the same axis and the relative gates would preserve the eigenspaces of its traceless quaternionic Hermitian matrix. If the three distinct axes spanned only a plane, each gate would fix it pointwise; this contradicts the one-dimensional fixed spaces of relative rotations. Thus their span $L$ has dimension three. Put $K=L^\perp$ and choose a unit $n_i\in L$ perpendicular to the two axes fixed by label $i$. The aligned gate acts by a three-dimensional rotation on $K\oplus\mathbb R n_i$ and fixes its complement. The lifts of this subgroup belong to the even Clifford algebra on these three directions, with unit coefficients on the scalar and three bivectors (the unit quaternions).

In a compatible complex Clifford basis use $X\otimes I,Y\otimes I$ for $K$ and $Z\otimes X,Z\otimes Y,Z\otimes Z$ for $L$, where $X,Y,Z$ are the Pauli matrices. Multiplying Clifford pairs now writes the three encodings in common input and output bases as
$$
 (a_i I+i b_i Z)\otimes I+
 i(c_i X+d_i Y)\otimes(n_i\cdot\sigma),\qquad
 a_i^2+b_i^2+c_i^2+d_i^2=1
$$
with real coefficients. Thus each has operator Schmidt rank at most two in the same qubit tensor factorization. Orthogonality reads $a_i a_j+b_i b_j+(c_i c_j+d_i d_j)n_i\cdot n_j=0$ for $i\ne j$. The payload axes $n_i$ can differ. A universal protocol for this jointly represented primitive class remains open; the fixed-split score calculation above proves success for the displayed interpolation.

The [Lean interpolation file](lean/SpinInterpolation.lean) checks the weighted endpoint-margin identity under its norm and orthogonality hypotheses, the common phase on a related graph split, and the strict inequalities for the two given score coefficients. The [rational checker](check_spin_interpolation.py) derives those coefficients, the one-way threshold, and the Gram minors from the encoded input. The LOCC reductions, primitivity and normal form are mathematical arguments. Nazeeh Abdul-Hadi specified the original question, resources and verification requirements. OpenAI Codex developed this partial result and used numerical exploration, exact Python arithmetic, Lean 4 and independent agent review.
