# A common two-qubit form for every orthogonal ququart triple

**Theorem.** After common changes of input and output bases and individual phases, all three ququart encoding unitaries have the form
$$
 U_i=(a_i I+i v_i\cdot\sigma)\otimes I+i\sigma_i\otimes(m_i\cdot\sigma),\qquad i=1,2,3,
$$
with $\sigma_1=X,\sigma_2=Y,\sigma_3=Z$. The scalars and vectors are real,
$$
 (v_i)_i=0,\qquad a_i^2+\|v_i\|^2+\|m_i\|^2=1,\qquad
 a_i a_j+v_i\cdot v_j=0\quad(i\ne j).
$$
Conversely every such choice gives an orthogonal unitary triple. The tensor factorization into two qubits is the same for all three labels. Thus each encoding has operator Schmidt rank at most two, with its second-qubit control axis allowed to depend on the label. After this transformation the first encoding need not be identity. These are changes of the local descriptions on the two parties and consume neither copies nor entanglement.

A dense test family has *nine independent real parameters*, six positive and three unrestricted. Rational parameters give exactly unitary matrices with Gaussian-rational entries, including their normalization. A strict unrestricted LOCC error gap anywhere would therefore have a Gaussian-rational witness in this family. For a positive answer, a uniform finite message bound on the rational test family would suffice. The proof below distinguishes these statements from exact attainment without a uniform round bound.

## Aligning the pairwise fixed spaces

Rephase the gates into $SU(4)$ and use the [real exterior-square representation](pencil-reduction.md), the spin cover of $SO(6)$. Denote the three rotations by $R_i$. The trace-zero relative gates have antipodal spectra. For special-unitary relatives write the four eigenvalues as $a,-a,b,-b$, where $ab=\pm1$. Among the six pairwise products at least two are $+1$. Thus $E_{ij}=\ker(R_i-R_j)$ has dimension at least two, including at repeated spectra.

The maps on the pair spaces fit together isometrically: send $x\in E_{ij}$ to $R_i x=R_j x$. For any two of these spaces the pairs share a label, so all cross inner products are preserved. Equality of the two Gram matrices of chosen bases proves that every linear relation is respected. Let $F$ be the common agreement space, the intersection of any two incident $E_{ij}$. We exhibit one common output rotation after which every gate fixes at least four real dimensions.

* If $F=0$, select a two-plane in each $E_{ij}$. Extend their common isometry to an orthogonal transformation. If they span less than six dimensions, choose orientation positive. If a negative orientation were forced, composing its inverse with each $R_i$ would give an improper orthogonal map fixing the four dimensions of its two incident planes. Such a map is a hyperplane reflection. Any two hyperplane reflections agree on at least four dimensions, so all $E_{ij}$ would have dimension at least four. Two such spaces in six dimensions cannot have zero intersection.
* If $\dim F=1$, take $F$ and a line in $E_{ij}\cap F^\perp$ for each pair. These span at most four dimensions, so extend the common isometry with positive orientation. Each aligned gate fixes at least three dimensions. The displacement rank of a proper orthogonal map is even (nonreal eigenvalues pair and the multiplicity of $-1$ is even), so each fixes at least four.
* If $\dim F\ge2$, first apply $R_1^T$ on the output, so all gates fix the same two-plane pointwise. On its four-dimensional complement use unit quaternions to write the three actions as $h\mapsto p_i h q_i^{-1}$. Choose unit quaternions $a,b$ perpendicular in $\mathbb R^4$ to the respective three conjugates $\bar p_i,\bar q_i$. Common left composition gives left and right quaternion factors $a p_i,b q_i$ with zero scalar parts. Any two pure unit quaternions are conjugate. The real space of $h$ intertwining them has dimension two: multiply one unit intertwiner by the two-dimensional commutant of a pure quaternion. Hence these three aligned gates also fix at least four dimensions.

The common output rotation lifts to a single ququart unitary. Each aligned $R_i$ now acts by a rotation through $2h_i$ on a real plane $L_i$, with identity on its orthogonal complement. Use an oriented orthonormal basis $u_i,v_i'$ of that plane, orienting it and choosing the spin lift so that $0\le h_i\le\pi/2$. Write $c_i=\cos h_i$, $s_i=\sin h_i$. In the even Clifford algebra the lifts are
$$
 c_i I+s_i\Gamma(u_i)\Gamma(v_i').
$$
Here the real Clifford generators are Hermitian with $\Gamma(u)^2=\|u\|^2 I$. Only even products are restricted to the four-dimensional half-spin representation. For $i\ne j$, orthogonality says
$$
 0=c_i c_j+s_i s_j\det G_{ij},
 \qquad G_{ij}=[u_i,v_i']^T[u_j,v_j'] .
$$
Indeed the normalized trace pairing of two bivectors is their Euclidean bivector inner product. The grade-two and grade-four terms in their product have zero trace on half-spin (in six dimensions the latter are dual to grade two). This proves the determinant formula. In particular, if $s_i s_j\ne0$, the determinant is nonpositive in these orientations.

## Choosing three perpendicular lines

We can choose one unit $u_i\in L_i$ from each plane so these three vectors are pairwise perpendicular. In fixed oriented plane coordinates write $J$ for the quarter turn. When all three pair determinants are negative, the unique line in $L_j$ perpendicular to a given line in $L_i$ has coordinates $JG_{ji}$ times its coordinates in $L_i$. The product of the three transfers around the cycle has negative determinant. Its two eigenvalues are real, nonzero and have opposite signs. Starting on either eigenline and applying the transfers gives the desired triple of lines. If a pair block $G_{ij}$ is singular, choose a unit $u_j$ from its kernel in $L_j$, choose $u_k\perp u_j$ in the remaining plane, and then choose $u_i\perp u_k$ in $L_i$; all of $L_i$ is already perpendicular to $u_j$. For a scalar gate ($s_i=0$) just select perpendicular lines from the other two planes and extend to an orthonormal triple. The scalar gate needs no rotating plane.

Let $A=\operatorname{span}(u_1,u_2,u_3)$ and use $u_i$ as the coordinate basis of $A$. Complete $u_i$ to an oriented orthonormal plane basis $u_i,v_i'$. In $A\oplus A^\perp$ write $v_i'=(p_i,q_i)$ so $u_i\cdot p_i=0$. On one half-spin space, the bivector $u_i\wedge p_i$ acts as $i(e_i\times p_i)\cdot\sigma\otimes I$, and $u_i\wedge q_i$ acts as $i\sigma_i\otimes(q_i\cdot\sigma)$. To check the identification, realize the six generators on three qubits as $\sigma_i\otimes I\otimes X$ and $I\otimes\sigma_j\otimes Y$, and restrict their products to a fixed $Z$ eigenspace on the last qubit. The opposite chirality changes the common sign of the mixed terms, absorbed into $q_i$. This gives the stated form with $v_i=s_i(e_i\times p_i)$ and $m_i=\pm s_i q_i$. The local two-qubit tensor labels in this calculation are a basis choice within each four-dimensional laboratory.

Conversely $(v_i\cdot\sigma)$ anticommutes with $\sigma_i$ when $(v_i)_i=0$, so the full traceless Hermitian part squares to $(\|v_i\|^2+\|m_i\|^2)I$. This proves unitarity. In the distinct-label trace pairing both mixed terms vanish by tracelessness on the second qubit, and the product terms vanish by $\operatorname{tr}(\sigma_i\sigma_j)=0$. The remaining equality is exactly $a_i a_j+v_i\cdot v_j=0$.

## Nine parameters with rational normalization

When the three scalar parts are nonzero, divide each representative by its scalar part before a final positive normalization. The resulting local vectors satisfy $v_i\cdot e_i=0$ and $v_i\cdot v_j=-1$. They are precisely
$$
 v_1=(0,-y,x),\qquad v_2=(z,0,-1/x),\qquad v_3=(-1/z,1/y,0)
$$
for nonzero real $x,y,z$: the distinct pairs share just one nonzero coordinate in their dot product. A diagonal proper rotation of the first Pauli axes can flip any two signs of $x,y,z$, with the corresponding signs absorbed into the tag rows $m_i$. Taking all three adjoints flips all three signs. Adjoint encodings describe exchanged parties up to conjugating the local instruments, so for **unrestricted two-way** distinguishability we may take $x,y,z>0$. Keep arbitrary nonzero signs instead if the initiating party is prescribed. By a common proper rotation on the second qubit the tag rows can be lower triangular, even when some rows vanish.

The remaining six inputs are $\tau_1,\tau_2,\tau_3>0$ and $m_{21},m_{31},m_{32}\in\mathbb R$. For each row $i$ take its strict lower-triangular prefix from the input and set
$$
 d_i=1+\|v_i\|^2+\sum_{j<i}m_{ij}^2,\quad
 m_{ii}=\frac{d_i-\tau_i^2}{2\tau_i},\quad
 n_i=\frac{d_i+\tau_i^2}{2\tau_i}.
$$
This parametrizes every last coordinate since $n_i^2-m_{ii}^2=d_i$ and conversely $\tau_i=n_i-m_{ii}>0$. Divide the gate with scalar part one by $n_i$. The entire construction uses rational arithmetic on rational inputs. The [generator](balanced_inputs.py) checks all three unitary identities and all pairwise Hilbert–Schmidt orthogonalities in exact matrix arithmetic, and prints the three normalized gates as exact real/imaginary pairs. From this folder run, for example, `python3 balanced_inputs.py 2 3 4 1 2 3 -1 2 -3`.

## Density, communication rounds and limits

Here is why omitting zero scalar parts from the nine-parameter chart is safe for density claims. Consider any aligned triple with $s_i>0$ and put $r_i=c_i/s_i\ge0$. Its plane Gram matrix $G$ is positive semidefinite with identity diagonal blocks and pair determinants $-r_i r_j$. Replace $G$ temporarily by $(1-\delta)G+\delta I_6$ for $0<\delta<1$. This makes it positive definite and multiplies every $r_i$ by $1-\delta$. Perturb the three cotangents slightly to strictly positive $r'_i$. Adjust each cross block and its transpose to determinant $-r'_i r'_j$; these adjustments can be arbitrarily small. Determinant has nonzero differential at any nonzero two-by-two matrix, and at the zero matrix one can use $\sqrt{r'_i r'_j}\operatorname{diag}(1,-1)$. Choose the changes within the positive-definiteness margin. Let $\delta$ and the changes tend to zero. Realizing the frames by positive matrix square roots followed by the same orthogonal alignment gives convergence to the original six frame columns (use the polar factor of the original frame matrix, extended orthogonally on its null space). The spin lifts converge using the displayed bivector formula. This constructs nearby admissible inputs with all scalar parts positive. For a scalar gate the other two gates have zero scalar parts by orthogonality, hence a repeated relative spectrum, an already [solved case](spectral-reduction.md).

It follows that the rational chart suffices to witness every strict gap below success one against the closure of LOCC: the mean input trace distance bounds the change of success uniformly over measurements. Conversely if all rational chart inputs admit a protocol with at most a fixed finite number of messages, compactness of that bounded-round measurement class gives exact protocols for the covered limits. Common input/output unitaries, conjugation, and exchanging the parties preserve these unrestricted properties. Without a uniform round bound, success tending to one on an approximating sequence alone does not prove exact attainment. The homogeneous form in the theorem includes the exceptional scalar parts exactly. [Bounded-round compactness](https://arxiv.org/abs/1210.4583)

No universal discrimination protocol or counterexample follows from this parametrization. In particular, measuring only the second qubit need not preserve orthogonality. The [controlled first-split theorem](controlled-splits.md) gives a measurement that preserves it for every input and a limitation of that strategy.

## Verification and contribution

The [Lean file](lean/BalancedPlanes.lean) verifies the reciprocal parameter identities, rational normalization and its converse, and linear kernel statements; the spin alignment, geometric construction and communication conclusions are proved above. Nazeeh Abdul-Hadi specified the unrestricted one-copy problem, resource model and verification requirements. OpenAI Codex derived the normal form and constructed the rational generator with independent agent review and Lean 4 checks.
