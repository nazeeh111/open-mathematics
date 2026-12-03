# Either party can initiate whenever one-way discrimination succeeds

For three orthogonal maximally entangled ququart states, exact one-way discrimination is independent of which party sends the message. One real trace test decides it, including at equality.

Normalize the encodings by a common left unitary and individual phases to $I,W,V$ with determinant one. Write $R,S$ for the real six-dimensional actions of $W,V$ on Hodge-fixed bivectors, $H=R^TS$, and set
$$
 A=R-R^T,\qquad B=S-S^T,\qquad C=H-H^T,\qquad M=ABC.
$$
Then **one classical message suffices exactly when**
$$
 \Delta=2\operatorname{tr}(M^2)-(\operatorname{tr}M)^2\ \geq 0 .
$$
Changing a fourth-root choice negates an exterior-square rotation at most and leaves the test invariant. A negative sign implies a positive error gap for one-way protocols in both directions, including limits. Feedback remains available. No extra shared entanglement is assumed.

The two directional conditions are distinguished in [Bandyopadhyay, Ghosh and Kar, Corollary 3](https://doi.org/10.1088/1367-2630/13/12/123013). [Nathanson](https://doi.org/10.1103/PhysRevA.88.062316) gives triples requiring two-way communication and proves universal PPT distinguishability in this dimension.

## A common diagonal form for each relative

Write $\mathcal S_U=\{D:D^T=D,\ U^T D+D U=0\}$. One-way success for $I,W,V$ is equivalent to finding symmetric unitaries in $\mathcal S_W,\mathcal S_V,\mathcal S_{W^*V}$ that are diagonal by a single unitary congruence. Sufficiency follows entrywise: an anticommuting form with nonzero diagonal entries in that basis forces the relative to have zero diagonal. The conjugate basis measurement at the sender then gives three orthogonal receiver vectors on every outcome.

Here are details establishing necessity even when some matrix entries vanish. Use a hollow ray and the coordinates in [the hollow-basis proof](hollow-ray.md). In its notation $W=L_1(1\oplus D_1 S_0)$, $V=L_2(1\oplus D_2 T_0)$, where the distinguished diagonal phases of $D_1,D_2$ are $\eta,\xi$. The columns of the completing unitary $Y$ satisfy
$$
 S_0Y=\bar Y,\qquad T_0 Y=\bar Y\Lambda,\qquad
 (\bar y_j)^* D_1^*J_3 D_2\bar y_j=0,
 \qquad \Lambda=\operatorname{diag}(\lambda_j).
$$
The last matrix is a phase times a Hermitian matrix with only entries 12 and 21, both nonzero. The products $Y_{1j}\bar Y_{2j}$ therefore lie on one real line in the complex plane. Choose row phases $D$ and column phases $E$ so $Y=DOE$ with $O$ real orthogonal: fix the relative phase of rows one and two from that line and rephase each column to make both entries real. The third row spans the complex orthogonal complement of two real rows and hence is real up to a phase. If the first two rows have disjoint support their relative phase is free. Choose it in this case, and use the vanishing diagonal equations in the overlapping case, so
$$
 D D_1^* J_3 D_2\bar D
$$
is skew-symmetric. Indeed, after removing the common Hermitian phase its off-diagonal entry must be purely imaginary when the real row entries overlap; in the disjoint case it can be made purely imaginary directly.

In the basis $e_0,Y$ diagonal unitary forms anticommuting in the stated transpose sense with the three relatives are, respectively,
$$
 \operatorname{diag}(1,\eta,\eta,\eta),\quad
 \operatorname{diag}(1,(\xi\lambda_j)_j),\quad
 \operatorname{diag}\!\left(1,
  (\lambda_j\bar D_{33}\bar E_{jj}/(D_{33}E_{jj}))_j\right).
$$
To check, the first relative has entries $W_{0j}=-\eta\bar Y_{1j}$, $W_{j0}=\bar Y_{1j}$ and a skew lower block. The second has $V_{0j}=-\xi\lambda_j\bar Y_{2j}$, $V_{j0}=\bar Y_{2j}$ and lower entries $\lambda_k(\bar y_j)^TJ_2\bar y_k$. The third has entries $(W^*V)_{0j}=\lambda_j\bar Y_{3j}$, $(W^*V)_{j0}=-Y_{3j}$ and lower entries $-\lambda_k E_{jj}\bar E_{kk} P_{jk}$, where $P=O^T D D_1^*J_3 D_2\bar D O$ is skew. Left multiplication by each displayed diagonal makes the corresponding relative skew. This proves necessity without a nonzero-entry hypothesis.

For symmetric unitaries $K^{-1},D,T$ the criterion for a common diagonal congruence is $DKT=TKD$. Indeed this is commutation of the unitaries $KD,KT$. In a joint orthonormal eigenbasis, $K^{-1}$ is block diagonal by congruence because both operators are symmetric with respect to it. In each joint eigenspace a unitary Takagi change diagonalizes the restricted form. It simultaneously diagonalizes $D,T$ there since they are scalar multiples of $K^{-1}$ on that block.

## Three real planes

We first apply the criterion to the reversed triple $I,W^*,V^*$ (complex conjugation converts these to the transposed encodings). Write $F=W^*V$. The first two form spaces equal those for $W,V$, since the defining anticommutation equation is invariant under inverting $U$. The third relative is $W F^* W^*$, so its form space consists of $T'=\bar W T W^*$ for $T\in\mathcal S_F$. With $K^{-1}\in\mathcal S_W$, $D\in\mathcal S_V$, symmetry of $DKT'$ is equivalent by congruence with $V$ to symmetry of the product
$$
 (DV)(K\bar W)(TF).
$$
Indeed $V^TD=-DV$ and $W^*V=F$. Each factor is a skew unitary.

Use the real six-space of skew four-by-four matrices whose upper entries in lexicographic order are $(a,b,c,\bar c,-\bar b,\bar a)$. Its inner product gives squared norm $|a|^2+|b|^2+|c|^2$. Any skew unitary can be made a unit vector here by a scalar phase: in dimension four the inverse of a skew matrix is expressed by its complementary entries divided by its Pfaffian, and unitarity gives the indicated conjugacies on setting the Pfaffian to one. The action $J\mapsto UJU^T$ for $U\in SU(4)$ preserves this space and norm.

Suppose all relative spectra are simple. As the three forms vary, the real vectors represented up to phase by $\overline{DV},K\bar W,\overline{TF}$ range independently over the unit circles of
$$
 E(S),\quad E(R),\quad E(H),\qquad E(G)=\operatorname{im}(G-G^T).
$$
For example in an $SU(4)$ eigenframe for $V$ the eigenvalues are $d,-d,e,-e$ with $de=\pm1$. The allowable symmetric forms consist of two disjoint off-diagonal swap blocks on the opposite pairs, with independent phase coefficients for unitaries. Multiplication by the diagonal gate turns the blocks skew. After complex conjugation and phase normalization the two bivector coefficients become conjugates and describe a full real unit circle. Its plane carries exterior eigenvalues $-d^2,-e^2$, a nonreal conjugate pair; on the other four dimensions the eigenvalues are $\pm1$. In the original coordinates conjugating $DV$ converts it back to a contravariant bivector. The same calculation applies to $TF$. The inverse form $K$ is already contravariant, so $K\bar W$ directly has that transformation law.

For these three unit real vectors $l,m,n$, symmetry of the product is exactly pairwise orthogonality. Writing $J(l)$ for their skew matrices, one has $J(l)\bar J(l)=-\|l\|^2 I$ by direct multiplication. Polarizing this identity, the sum of the Clifford products in the two orders $l,m,n$ and $n,m,l$ is $-2$ times the matrix of
$$
 (l\cdot m)n+(m\cdot n)l-(l\cdot n)m
$$
(with complex conjugation of the outer matrices as in the displayed product). Transposition reverses order and negates the product of three skew factors, so symmetry says precisely that this vector vanishes. Dotting with $l$ and $n$ gives $m\cdot n=l\cdot m=0$, then $l\cdot n=0$. Reversing these steps constructs the required symmetric forms from any three such orthogonal lines.

## Direction and sign

Pick a line in $E(A')$ for $A'=R$, i.e. in $\operatorname{im} A$. A skew map of rank two sends any vector whose projection on its image is nonzero to the perpendicular line in that image. Thus traversing the planes in the order $A,C,B,A$ gives return map $ABC$ on $\operatorname{im}A$. If all three pairwise projections between the planes are invertible, a mutually orthogonal choice exists precisely when this real two-dimensional return map has an eigenline. Its discriminant is $\Delta$ because its two traces in degrees one and two agree with those of the full matrix. If a projection is singular, choose a vector in one of the planes perpendicular to the entire second plane, then choose a vector in the third perpendicular to the first and finish in the second. In that case the return determinant is zero and $\Delta\geq0$ also holds.

Applying the reversed-triple test to $W^*,V^*$ recovers the forward direction. The new skew maps are $-A,-B,-R C R^T$, so compare $C'=R C R^T$ to $C$. The return determinant is unchanged. To see this, write each skew map as $t_i X_i J X_i^T$ for an orthonormal two-frame $X_i$, signed speed $t_i$, and the quarter-turn $J$. The determinant on the first plane is the product of $\prod_i t_i^2$ and the three cyclic determinants $\det(X_i^T X_j)$. Moving $X_C$ to $R X_C$ leaves its pair determinant with $X_A$ unchanged because $R$ preserves the oriented plane of $A$. For $B$, use $R=S H^T$ and that $H^T$ rotates the plane of $C$ with determinant one, while $S$ rotates the plane of $B$. This argument includes zero determinants.

The two traces have opposite signs:
$$
 \operatorname{tr}(ABC)+\operatorname{tr}(ABC')=0.
$$
One direct expansion uses letters $r,s$ for $R,S$ and capitals for inverses. Expand $(r-R)(s-S)(Rs-Sr+sR-rS)$, using this letter convention only in this sentence. The trace of a reduced word is invariant under cyclic permutation and inversion. The eight words from the first difference $Rs-Sr$ cancel the eight from $sR-rS$ under these two operations. The [word checker](check_directional.py) verifies the cancellation with signed multiplicities. Squaring the traces therefore gives the same discriminant in either direction. A repeated eigenvalue in any relative gives a one-message protocol in either direction by the [repeated-spectrum construction](spectral-reduction.md); the corresponding skew map vanishes and $\Delta=0$.

For a fixed negative input, approaching perfect one-way success would produce a hollow ray: refine sender effects to rank one, then at least one normalized ray has conditional error tending to zero for uniform priors. Each ray has uniform conditional label priors by maximal entanglement. Compactness of the ray space and of the receiver's three-outcome POVMs yields an exact hollow ray at the limit. This contradicts the sign test. The conclusion applies even if the initiating party is randomized, since neither direction can attain success arbitrarily close to one.

## What a threshold split means on a feedback-required input

Suppose a regular [quaternionic pencil split](pencil-score.md) has three pairwise nonparallel pulled vectors. Write $n_0,n_1,n_2$ for its unit output axes. The three vectors $n_i+n_j$ lie in the three output moving planes: the pencil identity is $A_{ij}w=s_{ij}(n_i+n_j)$ with $s_{ij}\ne0$. For any two distinct pairs their dot product is the same number
$$
 1+\sum_{i<j}n_i\cdot n_j
   = (\|n_0+n_1+n_2\|^2-1)/2 .
$$
At the continuation threshold this vanishes. If all three pair sums are nonzero, their lines therefore supply the orthogonal representatives in the direction test. Hence on a negative-discriminant input every regular threshold split must have $n_i=-n_j$ for some pair. This condition means the two corresponding support projections are complementary; conversely such a pair gives score one. Along any continuous family of regular splits avoiding complementary supports on a fixed negative input the score stays strictly on one side of the threshold. This identifies where a continuous search can change from success to failure. The later [universal protocol](paper/main.pdf) selects a successful signed-axis split on the regular feedback-required inputs and covers exceptional inputs by fixed-tree compactness.

## Reproduction and remaining question

Run `python3 check_directional.py` in this folder. Holding the other eight parameters of the [balanced family](balanced-encodings.md) fixed, the test certifies opposite signs for $m_{21}=-1$ and $m_{21}=-3/2$. The first input has independent [hollow-ray certificates](adapted-splits/). The second and a relative neighborhood require feedback for exact discrimination if a protocol exists. Any unrestricted counterexample must have $\Delta<0$; the [universal protocol](paper/main.pdf) resolves the negative region affirmatively.

Nazeeh Abdul-Hadi specified the unrestricted discrimination problem and verification requirements. OpenAI Codex generated and checked this reduction, including an independent agent investigation of the two initiating directions.

The [Lean 4 certificate](lean/mathlib/DirectionalTrace.lean) proves the universal sixteen-term trace cancellation under cyclicity and inversion invariance. Its only foundational axioms are the standard mathlib axioms. The Clifford reduction, common congruence and LOCC equivalence above are proved on paper.
