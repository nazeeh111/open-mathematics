# A specified triple that requires a nonprojective first effect at two messages

**Result.** The algebraic triple $I,W,V$ defined below is perfectly distinguishable from one copy by a two-message LOCC protocol with no extra shared entanglement. Alice has two full-rank effects. Bob has six rank-one outcomes on the first branch and seven on the second, then Alice reads the label. Neither direction admits a perfect one-way protocol. If the first measurement must have projector effects on the original four-dimensional input, even the supremum of success with one reply is strictly below one.

All of these conclusions persist for every orthogonal unitary triple within $10^{-12}$ of the specified encodings in each real and imaginary entry coordinate. The center is irreducible, does not admit a common factorization into tensor products of two qubit gates, and belongs to the strict [spectral chart](../spectral-reduction.md). This gives an explicit separating example; the center of the [earlier neighborhood](../feedback-interior.md) itself admitted a projective protocol. A private ancilla implementing the general first POVM is allowed. The restriction concerns the effects induced on the input.

With a projective first measurement, exactly three messages suffice on the same input and within a smaller certified neighborhood of radius $10^{-15}$ per real and imaginary entry coordinate. [Three-message protocol and certificates](projective-continuation/)

## Input and verification

The defining data are the integers at the start of [instance.py](instance.py). They give a skew-Hermitian $K$ with denominator $10^8$ and $R=(I-K)(I+K)^{-1}$. With $P_0=\operatorname{diag}(1,-1,0,0)$, $P_1=\operatorname{diag}(0,0,1,-1)$, write $(A,B;C,D)=[\operatorname{tr}(P_aRP_bR^*)]_{a,b=0,1}$. Set
$$
 q=(C^2+D^2-A^2-B^2)/(2(AB-CD)),\quad
 t=q+i\sqrt{1-q^2},\quad \bar w=-(A+Bt)/(C+Dt).
$$
Then $W=P_0+wP_1$, $V=R(P_0+tP_1)R^*$. The input checker verifies the definition with rational and quadratic-field arithmetic. In particular it checks orthogonality and simple spectra for all three relatives. The change of eigenbasis has no zero entries, excluding a common proper invariant subspace. The imaginary part of the trace of the commutator lies strictly between $0.42$ and $0.43$. A tensor product representation would give a tensor product of qubit commutators, each with determinant one and real trace.

Run these commands from this directory with standard Python 3 and assertions enabled.

```sh
python3 instance.py
python3 check_joint.py
python3 check_one_way.py
python3 check_projective.py
```

The first command verifies the input. The next three independently check the protocol, the one-way obstruction, and the two-plane obstruction. The one-way check replays 60,956 rational leaf inequalities. Its [compressed data](one_way_cover.json.gz) supply proposed subdivisions and multipliers; the checker verifies coverage and every inequality. Decimal arithmetic in the joint checker proposes an inverse, whose adequacy is independently certified by rational intervals.

## How the protocol is specified

Let $H$ be traceless Hermitian. Alice's physical effects are $(I+H)^T/2$ and $(I-H)^T/2$. On sign $s$, let $y_b$ be Bob's non-normalized rays, and let $p_b>0$ be their weights. With each ray restricted to its listed coordinate chart, the equations are
$$
 \operatorname{tr}(U_iHU_j^*)=0,\quad
 y_b^*U_i(I+sH)U_j^*y_b=0\quad(i>j),\qquad
 \sum_b p_b y_by_b^*=I .
$$
Alice sends the sign. Bob measures the effects $p_b y_b y_b^*$ on his entire system and sends $b$. The three surviving Alice vectors on that transcript are pairwise orthogonal by the displayed equations. Alice measures in a basis extending their normalized directions. All outcomes use a single copy.

[The seed](coupled_seed.json) defines **exact effects and rays**, jointly, by a unique root in the given box. There are 15 real entries for $H$ and seven coordinates per ray (six real ray coordinates after fixing one complex component at one, and one weight). Of the resulting 106 coordinates, two are held fixed and 104 varied. There are six real first-effect equations, 78 real ray equations, and ten selected completeness coordinates on each branch. The other six completeness coordinates on each branch follow because the six trace functionals have a nonsingular minor on the omitted coordinates. Both the projector sum and the identity are in this trace kernel.

[The joint verifier](check_joint.py) uses boxes of radius $10^{-7}$ for the moving coordinates and input enclosures widened by $10^{-12}$ beyond the error on the exact encodings. For the square system $F=0$ it constructs a fixed rational preconditioner $T$ and bounds $\|I-TF'\|_\infty$ on the entire box and $\|TF(x_0)\|_\infty$ at its center. The bounds are respectively below $0.00054$ and $1.7\cdot10^{-9}$, so $x\mapsto x-TF(x)$ maps the box strictly into itself and is a contraction. Its unique fixed point solves the equations since $T$ is invertible. The checker also certifies $\|H\|_F<1$, positive weights, and invertibility of each omitted-coordinate minor. The protocol is exact for each input. The numerical precision of the search does not become a discrimination error or a limit on the number of quantum operations.

## Why a rank-one first outcome cannot occur

For the center, $x^*Wx=0$ forces equality of the two within-pair probabilities in coordinates $(0,1)$ and $(2,3)$, since $w$ is nonreal. Write any such unit vector as $x=(a,az,b,bz')/\sqrt2$ with $|a|^2+|b|^2=1$ and $|z|=|z'|=1$. For fixed $z,z'$, the real and imaginary parts of the two expectations for $V,W^*V$ have form $c+Mr$ for the unit Bloch vector $r\in\mathbb R^3$ of $(a,b)$. The reverse direction uses the transposed encodings.

[The verifier](check_one_way.py) covers each circle by $\pm(1+i t)/(1-i t)$ on $[-1,1]$. For a rational patch center and multiplier $\lambda$, positivity of $Q=M^TM-\lambda I$ gives the lower bound
$$
 \|c+Mr\|^2\ge \|c\|^2+\lambda-(M^Tc)^T Q^{-1}(M^Tc),\qquad \|r\|=1 .
$$
This follows by completing the square. Sylvester's criterion, rational phase evaluation, and a norm bound over the whole patch prove that the two-overlap norm is greater than $10^{-3}$ on every exactly $W$-hollow ray. In detail, the phase maps have derivative bounded by two; the two-column flat-vector embedding changes in operator norm by at most $\sqrt2$ times the parameter radius. Each of the four real-form expectations changes by at most twice that bound times its operator norm. The checker uses the resulting conservative bound of eight times the parameter radius for the four-vector norm, with a separate allowance for the encoding enclosure.

For a general unit vector let $d$ be the Euclidean norm of its three complex relative expectations. At the center $|\Im w|>1/2$, so the two within-pair probability imbalances are at most $3d$ and $2d$. Equalizing the two probabilities in each pair while retaining phases changes the vector by at most $\sqrt{5d}$ in norm, using $(\sqrt a-\sqrt b)^2\le |a-b|$. The two-overlap norm changes by at most $4\sqrt{5d}$. Thus $10^{-3}<d+\sqrt{80d}$, which implies $d>10^{-8}$ in both directions. For the widened input enclosures, each relative matrix changes by at most $2(4\sqrt2)10^{-12}$ in operator norm by unitarity, so the full expectation norm changes by less than $2\cdot10^{-11}$. This gap excludes even a single rank-one first outcome in a perfect protocol.

## Why two rank-two projector effects cannot work

We use the [common Bob decomposition forced by both replies](../binary-projective-limit.md). Denote Alice's first input plane in transposed coordinates by $P$ (also its orthogonal projector), and let $J=2P-I$. Bob's supports $U_i P U_i^*$ must each split as one line in each of two fixed Bob planes. In either plane the corresponding three unit Bloch vectors have zero in their convex hull. An edge is mismatched if its two overlap magnitudes, one from each plane, differ. As proved in the linked argument, the only possibilities are zero or two mismatches.

**Zero mismatches.** The two ordered triples of Bloch vectors have the same Gram matrix, so any convex weights summing the first triple to zero also sum the second to zero. Hence
$$
 L(p)J:=\sum_i p_i U_i J U_i^*=0,\qquad
 0\le p_i\le1/2,\qquad \sum p_i=1 .
$$
The upper bound on each weight follows by the triangle inequality since the three conjugated $J$ have the same nonzero norm. Orthogonality after the first measurement requires $C J=0$, where $C$ collects the real and imaginary parts of $\operatorname{tr}(J U_i^*U_j)$ for $i<j$.

[The projective verifier](check_projective.py) excludes even nonzero traceless Hermitian $J$ satisfying these linear conditions, without using $J^2=I$. The possible weights range over the triangle with vertices equal to the three permutations of $(1/2,1/2,0)$. In a subtriangle with centroid $c$, for each vertex $v$ it verifies positivity of the quadratic form
$$
 J\longmapsto \langle L(c)J,L(v)J\rangle_F+10\|C J\|^2
$$
in 15 real Hermitian coordinates. The first inner product is real. By linearity in $v$, it is enough to check the three vertices for a fixed centroid. On $\ker C$ the penalty vanishes, so $L(p)J=0$ there forces $J=0$. The exact interval tests cover the weight triangle in four cells for Alice first and seven for Bob first.

**Two mismatches.** Let $k$ be the shared vertex and let $Q$ project onto either Bob plane. Each $U_i^*Q U_i$ reduces both Alice planes, with rank one on each. On a mismatched edge, the orthogonality equation for two lifts into Bob's split is $a z+b\bar z=0$ with $|a|\ne|b|$, after removing a common phase. Here $a,b$ are the two Bob overlaps and $z,\bar z$ are the diagonal entries of the relative $SU(2)$ lift on the chosen Alice plane. Thus $z=0$, and the two restrictions of $U_i^*Q U_i$ are complementary along that edge. Complementing the Bob rays preserves the overlap magnitudes, so this holds on the other Alice branch as well. For $i\ne k$ we get $U_i^*Q U_i=I-U_k^*Q U_k$. The nonzero Hermitian matrix $2U_k^*Q U_k-I$ must therefore anticommute with both relatives $U_k^*U_i$. For each $k$ the verifier proves the stacked anticommutator map has positive definite real Gram matrix, ruling this out. Both mismatch tests are performed for the encodings and their transposes over the widened input intervals.

A nontrivial projective measurement on a four-dimensional input has a rank-one effect or consists of two rank-two effects. A trivial first measurement reduces to one-way discrimination. These cases exhaust both initiating directions. Compactness of the restricted measurement class gives a strict success gap even under limits, as in the [dimension argument](../binary-projective-limit.md). The general-effect protocol above attains one in two messages; this example does not give a negative answer to the unrestricted universal question.

## Contribution and scope

The eigenbasis and joint measurement seeds were found in an AI-assisted numerical search with Python, NumPy and SciPy. The published checks use only Python's standard library. Nazeeh Abdul-Hadi selected the research question and specified the one-copy resources, round conventions, verification standard and publication criteria. The separation, its neighborhood and the exact certificate checks are partial results on that question. See [the Lean scope](../lean/README.md) for the algebra formally checked there. The interval, geometric and operational arguments are not a full Lean formalization.
