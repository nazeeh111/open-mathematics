# Can a local filter reduce an unknown ququart triple to the solved qutrit case?

Three orthogonal maximally entangled qutrit states can be distinguished with one classical message. A possible ququart protocol would first convert the unknown triple to such an ensemble. **On a dense relatively open subset of the simple irreducible ququart inputs, even a single product Kraus outcome cannot make this conversion.** For each input in that subset there is a positive gap from the target among normalized triples attainable on individual outcomes, even with arbitrarily small heralding probabilities. An explicit open neighborhood with this obstruction nevertheless admits exact two-message discrimination. [Qutrit discrimination theorem](https://arxiv.org/abs/quant-ph/0411110) · [Two-message protocol on the neighborhood](full-rank-feedback.md)

The target here is three normalized, pairwise orthogonal, maximally entangled vectors in **common** local qutrit spaces. Their individual phases and bases and the probability of the successful outcome can vary. Each party may use private ancillas. At a refined classical history all cumulative local operators compose to one product Kraus operator. A successful history producing this target can be compressed locally to its common output supports. The theorem therefore applies at any finite depth, including the terminating histories of protocols of unbounded depth. It is an obstruction to this intermediate conversion. General discrimination can use branches with smaller entanglement or eliminate labels.

## A test for one successful branch

Use encodings $U_i$ for $(I\otimes U_i)\Phi_4$, $i=0,1,2$. A product outcome with qutrit output has coefficient matrices proportional to $L U_i R$, where $L$ is $3\times4$ and $R$ is $4\times3$ (absorbing Alice's transpose). Both filters must have rank three. Write $S=\mathrm{im}\,R=\ker r$ for a nonzero row $r$, and $\ker L=\mathbb C b$. The induced maps
$$
 C_i:S\longrightarrow \mathbb C^4/\mathbb C b,\qquad v\longmapsto [U_i v]
$$
are invertible exactly when $d_i=rU_i^{-1}b\ne0$. Choose bases of both spaces. Changing local filters without changing these supports allows arbitrary common invertible left and right changes on the $C_i$. Scale the filters down to contractions to realize any such changes with positive probability.

Write $D_i=C_0^{-1}C_i$. A successful filter exists on these supports exactly when both of the following hold.

1. $\operatorname{tr}(C_i^{-1}C_j)=0$ for every $i\ne j$.
2. There is a positive definite Hermitian $G$ satisfying $D_i^*GD_i=|\det D_i|^{2/3}G$ for $i=1,2$.

Indeed, after normalizing the first output to a scalar multiple of identity by an output unitary, the relative matrices must be simultaneously similar to scalar multiples of unitaries. The pullback of their usual inner product gives $G$. The scalar in each metric equation is forced by determinants. Conversely the common changes giving $G^{1/2}D_iG^{-1/2}$ yield the required scalar unitaries. Their pairwise Hilbert–Schmidt orthogonality is exactly condition 1.

There is also an eigenvalue version of condition 2. Assuming condition 1, normalize $D_1,D_2$ by cube roots of their determinants to $A,B\in SL_3(\mathbb C)$, and put $C=A^{-1}B$. Each of $A,B,C$ and its inverse has zero trace. Its characteristic polynomial is therefore $z^3-1$. Write $T=CA^{-1}$, $S_1=ATA^{-1}$, $S_2=A^2TA^{-2}$. Expanding $C^3=B^3=I$ using $A^3=I$ gives $TS_1S_2=S_1TS_2=I$. Hence $T,S_1$ commute. Condition 2 is equivalent to $T$ being diagonalizable with all eigenvalues of modulus one. Necessity follows in the common metric since determinant normalization removes the positive scale. For sufficiency, $S_1$ is conjugate to $T$, so the two commute and have a common eigenbasis. Choose a metric in which that basis is orthonormal. Then $T,S_1,S_2=(TS_1)^{-1}$ are isometries. Conjugation by $A$ cycles them, so the sum of the pullbacks of this metric by $I,A,A^2$ still makes them isometries and also makes $A$ an isometry. This gives the desired metric for $C=TA$ and $B=AC$. The [Lean group identities](lean/QutritCompression.lean) check the two expansions and commutation.

## Six equations for the two supports

On $S$, $C_i^{-1}C_j$ is represented by the restriction of
$$
 M_{ij}=(I-U_i^{-1}br/d_i)U_i^{-1}U_j .
$$
Its range lies in $S$, so the trace on $S$ equals the ambient trace. Unitarity and input orthogonality give $\operatorname{tr}(U_i^{-1}U_j)=0$ for $i\ne j$. This gives six bilinear equations, one per ordered pair,
$$
 rU_i^{-1}U_jU_i^{-1}b=0 .
$$
These cut the Segre variety $\mathbb P^3\times\mathbb P^3$ by six hyperplanes. The covector and vector are independent complex projective coordinates. Only solutions with all $d_i\ne0$ yield invertible compressions.

As an elementary check, the feedback-requiring reducible triples have normal form $U_i=\operatorname{diag}(1,z_i)\otimes P_i$, with $(P_0,P_1,P_2)=(I,X,Z)$, $z_0=1$ and all distinct-label phase ratios nonreal. Write $b=(u,v)$ and $r=(p,q)$. For fixed $j$ the two choices $i\ne j$ give, up to overall signs, $pP_j u+(z_j/z_i^2)qP_jv=0$. The two phases are distinct, so both terms vanish. For nonzero $u$ the three vectors $u,Xu,Zu$ span the qubit because $X,Z$ have no common eigenline. Hence $u\ne0$ implies $p=0$, and $v\ne0$ implies $q=0$. In all cases $d_0=rb=0$. This rules out a successful qutrit branch on the whole family. [Reducible classification](spectral-reduction.md)

## An irreducible witness and its neighborhood

Use the [real-eigenframe input](full-rank-feedback.md) with phase real part $51164507/107033232$. The [verifier](feedback-chart/qutrit-compression/check.py) certifies 20 regular solutions in disjoint projective boxes from the [rational seeds](feedback-chart/qutrit-compression/supports.json). The enclosures allow every normalized orthogonal input within $10^{-12}$ in each real and imaginary entry. For each solution the verifier constructs graph bases of both hyperplanes and proves that the three induced matrices are invertible.

These solutions exhaust the section, including solutions outside the chosen affine charts. The Segre degree is $\binom63=20$ from the coefficient of $h^3k^3$ in $(h+k)^6$. If there were another point, perturb the six hyperplanes slightly through that point so their differentials there become independent. Ambient linear forms through the point span the cotangent space of the embedded smooth variety, so this perturbation is possible. The 20 simple roots persist in separate neighborhoods avoiding the extra point. A further generic perturbation would then have at least 21 simple roots, exceeding the degree. This also excludes a positive-dimensional additional component.

Put $K=D_1D_2D_1^{-1}D_2^{-1}$. Common similarity to scaled unitaries makes $K$ unitary in a positive metric, so $\operatorname{tr}K^{-1}=\overline{\operatorname{tr}K}$. For every one of the 20 roots a real or imaginary coordinate of this difference has absolute value greater than $1.80373$. The verifier checks a stronger separation used below. Taking the inverse trace at *any* root and the conjugate direct trace at *any* root, all 400 comparisons differ in some coordinate by more than $0.18149$. The numerical thresholds quoted here are rounded down from rational interval bounds.

## Why the obstruction is generic

We give the closed algebraic conditions needed for density, since the same-root test on one neighborhood alone would only be a local result. With formal supports $x=(r,b)$ put $h(x)=d_0^2d_1d_2$. The rational traces $\operatorname{tr}K$ and $\operatorname{tr}K^{-1}$ have expressions $k_+(x)/h(x)$ and $k_-(x)/h(x)$. For the first trace, multiply the four ambient operators $M_{01}M_{02}M_{10}M_{20}$ and take the trace. For the inverse use $M_{02}M_{01}M_{20}M_{10}$. Each product maps to $S$ and restricts to the prescribed operator there. Multiplication by $h$ gives bihomogeneous polynomials of bidegree $(4,4)$ even at denominator zeros.

Take an independent projective pair $y$ for the six equations with conjugated coefficients. Use a bar on a polynomial to conjugate its coefficients. Impose the six equations on $x$, the six conjugated equations on $y$, and
$$
 k_-(x)\bar h(y)-h(x)\bar k_+(y)=0.
$$
Every successful compression satisfies these equations with $y=\bar x$. Allowing independent $y$ permits algebraic projection. Write gate entries in real and imaginary coordinates before complexifying the parameters, using $U_i^*$ as the polynomial expression for $U_i^{-1}$ on physical inputs. All equations are multihomogeneous in the four projective factors. Their incidence projects to a Zariski-closed set of parameters by properness of projective space. Denominator-zero solutions are included in this larger exceptional set. At the witness there are exactly 20 candidates for each section and every denominator is nonzero. The 400 comparisons exclude the full incidence fiber. [Projective space and universally closed projections](https://stacks.math.columbia.edu/tag/01ND)

For density use the [strict spectral chart and its density proof](spectral-reduction.md). Common left and right unitary changes and rephasing the labels preserve the support equations, invertibility and the cross-pair trace test by change of frames and cancellation of scalars. The witness neighborhood therefore supplies a good strict-chart point. On this chart the base is a unitary relative eigenframe, rationally parametrized on a dense Cayley chart by real coordinates. The phase choices are rational functions of those coordinates and one square root with two signs. Both sheets at the chosen frame are good. Indeed switching sheets replaces the normalized gates by their adjoints. Orthogonal-frame compressions on interchanged supports then become $C_i^*$, giving relative matrices simultaneously similar to $D_i^*$. Their commutator is similar to $(K^{-1})^*$, since reversing the product inside the adjoint gives a cyclic permutation of the inverse commutator. This exchanges the two sets in the cross-pair test up to conjugation. The support equations for the adjoint input are the conjugate transposes of those for the original with supports exchanged, so this accounts for every candidate.

Choose a polynomial vanishing on the closed exceptional projection and nonzero at both good sheet points (a generic linear combination of defining polynomials suffices). Substitute the parametrization and multiply the values for the two signs. After clearing chart denominators this is a polynomial in the real Cayley coordinates, nonzero at the chosen frame, so its zero set has empty interior in every open part of the chart. The complement is dense on both sheets. The strict chart is dense among simple irreducible inputs and the exceptional projection is closed. This proves the stated relative open density. All uses of genericity here concern conversion to the specified target.

## Arbitrarily rare filters and limiting scope

Suppose a sequence of product outcomes on a fixed input produces, for each label, a nonzero normalized output tending to an orthogonal qutrit maximally entangled triple. By compactness it suffices that the distance to the set of such triples tend to zero. Along a subsequence all three output matrices are invertible. Write $N_i=L U_i R$ and normalize each by its Frobenius norm, $H_i=N_i/\|N_i\|_F$. Then $H_i$ approach scaled unitaries of fixed nonzero norm. For $i\ne j$,
$$
 \frac{|\operatorname{tr}(N_i^{-1}N_j)|}{|\det(N_i^{-1}N_j)|^{1/3}}
 =\frac{|\operatorname{tr}(H_i^{-1}H_j)|}{|\det(H_i^{-1}H_j)|^{1/3}}\longrightarrow0 .
$$
Choose unit representatives $r,b$. Common filter changes preserve the relative traces and determinants by similarity. The determinant formula for the hyperplane compression gives $|\det(C_i^{-1}C_j)|=|d_j/d_i|$: complete orthonormal source and target frames by the unit normals and use the cofactor formula for the last diagonal entry of the inverse full matrix. The unitary determinants have modulus one and the frame factors cancel. Consequently $|rU_i^{-1}U_jU_i^{-1}b|=o(1)|d_i|^{2/3}|d_j|^{1/3}\to0$, even for unbounded inter-label success ratios. The commutator of the two output relative matrices is similar to $K$; rescaling each output does not change this commutator. Its traces thus tend to those of a unitary commutator. The polynomial cross-pair equation at $y=\bar x$ has residual tending to zero since $|h|\le1$. Taking limits of the unit normals gives a point of the excluded projective incidence. This proves a positive normalized-output distance for each good input, with no lower bound imposed on the success probabilities.

The limiting assertion concerns a single refined product outcome with all three normalized outputs. It does not bound the success probability of general LOCC discrimination. In particular the verified neighborhood has perfect discrimination in two messages, without this conversion.

## Reproduction and verification scope

Run `python3 feedback-chart/qutrit-compression/check.py` from this problem folder. The checker uses standard-library rational intervals; floating-point preconditioners are verified by contraction inequalities. The directed overlap equations, projective exhaustion, density and limiting argument are mathematical proofs above. With Lean and mathlib 4.19.0, run `lake env lean /absolute/path/to/QutritCompression.lean` from a mathlib environment. Lean checks the three stated abstract group identities and prints their axiom dependencies.

Nazeeh Abdul-Hadi specified the one-copy unrestricted problem, the resource restrictions and the verification requirements. OpenAI Codex derived and drafted this partial result, searched for support roots numerically with NumPy and SciPy, implemented the interval and Lean checks, and used independent agent review. The universal discrimination problem remains open in this work.
