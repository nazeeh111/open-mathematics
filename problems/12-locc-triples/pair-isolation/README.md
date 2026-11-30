# Orthogonal-pair first effects fail on the quaternionic fixture

On the [exact quaternionic fixture](../spin-fixture.py), neither party can start a perfect protocol with effects that give some designated pair of labels orthogonal supports on the other side. The pair may depend on the first outcome. In fact, no nonzero first effect of this form preserves all three pairwise orthogonalities. There is a uniform positive error gap for this first-measurement class, even if the continuation may use an arbitrary global measurement. The same fixture has a [three-message protocol](../spin-continuation/) with a different projective first measurement.

Run `python3 check_pair_isolation.py` in this directory. The checker loads the canonical rational gates and covers the full phase torus for each of the three pairs in either initiating direction. It uses standard-library arithmetic, importing interval and matrix utilities from the adjacent certificates. The [cover data](isotropic_spin_cover.json.gz) supply coordinate choices and candidate witnesses. The checker verifies their margins and complete coverage.

## The first-measurement class

Use the encodings $U_i$ and transposed coordinates for the first effect $E$. Its output supports on Bob are $U_i S$, where $S=\operatorname{ran}E$. Orthogonality of the designated pair $i,j$ means that $S$ is orthogonal to $U_i^*U_j S$. Since $U_i^*U_j$ is unitary on dimension four, this forces $\dim S\le2$. If a rank-two effect of this form also preserves all orthogonalities, it gives a simple one-reply continuation. Bob can project onto the complementary support planes of the designated pair, killing one endpoint of the pair on each branch, while retaining the overlap zero of the surviving endpoint with the third state. He can distinguish the surviving pair with a Bob-first two-state measurement and send the combined outcome to Alice. A rank-one first effect preserving orthogonality already lets Bob read the label.

## Phase parametrization

For every relative gate in the fixture, the checker verifies the conditions for a simple spectrum with four eigenvalues
$$
\lambda,-\lambda,\bar\lambda,-\bar\lambda,\qquad
\lambda=c+i s,\qquad c,s>0.
$$
Unitarity and quaternionic symmetry give conjugate pairing. Tracelessness gives antipodal pairing because the characteristic polynomial is even. The second trace determines $c^2=(4+\operatorname{tr}((U_i^*U_j)^2))/8$. The checker obtains $0<c^2<1$. These are therefore four distinct eigenvalues. For each eigenvalue an exact spectral polynomial applied to a specified coordinate vector gives an eigenvector. Rational outward square-root enclosures bound its normalization.

In this eigenbasis write $S$ in the two antipodal coordinate pairs. Since $\lambda$ and $\bar\lambda$ are real-linearly independent, the compression of the relative gate vanishes only if each pair's $\operatorname{diag}(1,-1)$ form vanishes. More explicitly, the two compressed signature matrices are Hermitian, and their linear combination with coefficients $\lambda,\bar\lambda$ can be zero only when both vanish, by taking its Hermitian and skew-Hermitian parts. The projection of $S$ into each pair is thus contained in a one-dimensional balanced line. Every admissible $S$ is therefore contained in the span of the two orthonormal columns
$$
p_1=2^{-1/2}(1,x,0,0)^T,\qquad
p_2=2^{-1/2}(0,0,1,y)^T,\qquad |x|=|y|=1.
$$
If a projection into one pair vanishes, its balanced line may be chosen arbitrarily. This includes all rank-one effects as well as all rank-two effects. Normalize the trace of $E$ to one and write its restriction to this plane as $(I_2+r\cdot\sigma)/2$, with real $r$ satisfying $\|r\|\le1$.

## Cover certificate

For fixed $x,y$, compress the other two relative gates to $(p_1,p_2)$. Let $M$ be the real four-by-four matrix whose action on $(1,r)$ gives the real and imaginary trace equations for those gates, omitting a factor of $1/2$. Use the four torus charts
$$
x=\epsilon_1\frac{1+i t_1}{1-i t_1},\qquad
y=\epsilon_2\frac{1+i t_2}{1-i t_2},\qquad
t_1,t_2\in[-1,1],\quad \epsilon_1,\epsilon_2\in\{-1,1\}.
$$
Each chart is covered by a tree of midpoint subdivisions, with each interior cell divided into all four children. At a leaf of radius $\delta$ in maximum norm, the checker reads a rational row witness $v$ with $\|v\|\le1$. At the center write $v^T M=(a,b)$, where $b$ has three entries. It verifies
$$
a-\|b\|>8\delta
$$
using interval bounds. This excludes a feasible Bloch vector throughout the cell. To obtain the variation bound, combine the two original relative gates into the Hermitian matrix defining the real functional $v^T M(1,r)$. The Euclidean bound on $v$ and the two unitary operator norms give a Hermitian operator norm at most $\sqrt 2$, before compression. The phase maps have derivative modulus at most two, so the change in the orthonormal frame matrix has operator norm at most $\sqrt 2\,\delta$. By adding and subtracting the mixed compression, the compressed operator changes in operator norm by at most $4\delta$. The displayed functional uses $I+r\cdot\sigma$ rather than the trace-one state $(I+r\cdot\sigma)/2$, so its change is at most twice that bound. This gives $8\delta$ in the checked inequality.

For any normalized first effect that isolates a pair, the certificate proves that the three conditional unit vectors cannot all be orthogonal. The set of such effects is compact, since it is the union of the three closed sets specified by $E U_i^*U_j E=0$ inside the trace-one positive cone. Conditional states vary continuously with $\sqrt E$. Maximizing their equal-prior success over the compact set of global three-label POVMs and this compact effect set therefore gives a common maximum strictly smaller than one. The first-outcome probabilities of maximally entangled states are independent of the label. Any instrument with the specified first effect is a local channel applied to its square-root filtered state, so the global continuation bound also covers such instruments. Averaging the branch bound gives the same strict gap for any number of outcomes. Swapping parties transposes the encodings, and conjugation of the full protocol gives the adjoints used by the reverse checker.

The smallest certified leaf margin over the six covers is at least $m=0.00002380$ in the displayed normalization. Because the witness has norm at most one, the vector of the two complex conditional overlaps has norm at least $m/2$. One of those overlaps therefore has magnitude at least $m/(2\sqrt2)$. The two-state minimum-error bound on that pair gives an equal-prior three-label error of at least $m^2/48$. This quantitative estimate is conservative.
