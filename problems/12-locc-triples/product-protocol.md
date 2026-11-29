# Two messages suffice for product-unitary triples

**Theorem.** Suppose known local basis changes put the three encoding matrices in the form $A_j\otimes B_j$, with both factors two-by-two unitaries. If the three input states are pairwise orthogonal, Alice and Bob can perfectly discriminate them from one copy, using at most two classical messages and no ancillary shared entanglement. Equivalently, both relative unitaries after normalizing the first label to the identity need only admit a common tensor factorization into qubit unitaries. Each label is the product of two maximally entangled qubit pairs across the parties.

For every pair of labels at least one factor has orthogonal Bell states, since the full trace overlap factors. If neither factor covers all three pairs, choose a factor covering two pairs and use the other factor for the remaining pair. For the two pairs in the first factor the two relative qubit gates are traceless and hence phases times Pauli matrices along two real axes. Alice uses the conjugate of a basis along an axis perpendicular to both. She does the same on the other factor for its designated pair. Whatever the two outcomes, each pair of conditional Bob states is orthogonal in at least one factor. Alice sends both outcomes and Bob identifies the label. This reasoning also works if a designated pair is orthogonal on both factors.

It remains to handle three orthogonal Bell states on a single factor, called the payload. The other pair is the tag. Choose phases so the three tag gates have determinant one, and form their unit-quaternion Gram matrix $g_{jk}=\operatorname{tr}(B_j^*B_k)/2$, real. If any entry off the diagonal is zero, assign that pair to the tag and the other two pairs to the payload in the preceding protocol. If $g_{01}g_{12}g_{20}<0$, the [pure-tag exclusion construction](product-tags.md) supplies a two-message protocol. We give the remaining positive-product construction below.

## Choosing an equatorial direction

Choose signs of the three quaternion representatives so all three off-diagonal entries are positive. This changes only physically irrelevant global phases. Let $j,k$ have the smallest entry, $g_{jk}=\cos\beta$, and call the remaining label $i$. If $\beta=0$ all tag gates agree up to phase. The known tag Bell pair can then teleport Alice's payload qubit to Bob, who measures the orthogonal payloads. Hence assume $0<\beta<\pi/2$.

A common left multiplication and conjugation put $B_j=I$, $B_k=e^{i\beta Z}$. Write
$$
 B_i=\begin{pmatrix}a&b\\-\bar b&\bar a\end{pmatrix},\qquad \delta=\arg a .
$$
Here $\Re a=g_{ji}\ge\cos\beta$ and $\Re(e^{-i\beta}a)=g_{ki}\ge\cos\beta$. Since $|a|\le1$, the first inequality gives $|\delta|\le\beta$, and the second then gives $0\le\delta\le\beta$. The gate $e^{-i\delta Z}B_i$ has real diagonal. In its special-unitary expression $a_0 I+i v\cdot\sigma$ this says $v_z=0$. Choose a unit equatorial vector $t$ parallel to $v$, or any equatorial vector if $v=0$. This gate fixes $t\cdot\sigma$ under conjugation.

Define $r_l$ by $r_l\cdot\sigma=B_l(t\cdot\sigma)B_l^*$. The three equatorial vectors $r_j,r_i,r_k$ have azimuths displaced from $t$ by $0,-2\delta,-2\beta$. In particular $r_i$ lies on the shorter arc between $r_j$ and $r_k$. Write $r_i=c_jr_j+c_kr_k$ with $c_j,c_k\ge0$. Explicitly the coefficients are $\sin(2\beta-2\delta)/\sin(2\beta)$ and $\sin(2\delta)/\sin(2\beta)$. Normalize $(c_j,c_k,1)$ to obtain probabilities satisfying
$$
 p_j r_j+p_k r_k-p_i r_i=0 .
$$

## Measuring the payload and tag together

Normalize the payload gates to $A_j=I,A_k=Z,A_i=X$. This uses a common left multiplication, independent label phases and a common basis rotation because the two traceless relatives at $j$ have perpendicular Pauli axes. Put $U_l=A_l\otimes B_l$, $T=t\cdot\sigma$, and $s_j=s_k=1$, $s_i=-1$. In transposed effect coordinates Alice measures the two projections
$$
 S_h=(I+hZ\otimes T)/2,\qquad h\in\{+1,-1\}.
$$
Her physical projector is $S_h^T$. Each outcome has probability $1/2$. For distinct labels $m,n$, $\operatorname{tr}(S_h U_m^* U_n)=0$. Indeed, the identity contribution vanishes by input orthogonality. The $Z$ trace on the payload vanishes for pairs involving $i$, and for the pair $j,k$ the tag trace $\operatorname{tr}(T e^{i\beta Z})$ vanishes by equatoriality.

Alice sends $h$. Label $l$ has Bob support equal to the range of
$$
 Q_l=U_l S_h U_l^*=(I+h s_l Z\otimes(r_l\cdot\sigma))/2 .
$$
Bob uses the three effects $F_l=2p_l(I-Q_l)$. They are positive, their sum is the identity by the signed vector equation, and outcome $l$ excludes label $l$.

To check what survives, the unnormalized cross overlap on outcome $l$ is proportional to $\operatorname{tr}(S_h U_m^*F_l U_n)$. The identity term of $F_l$ has already been checked. For a surviving pair involving $i$, the payload matrix $A_m^*ZA_n$ is off-diagonal, and both its ordinary trace and its trace against $Z$ vanish. For the surviving pair $j,k$, necessarily $l=i$, and $A_j^*ZA_k=I$. The $Z$ term of $S_h$ then drops out; the remaining tag trace is $\operatorname{tr}((r_i\cdot\sigma)e^{i\beta Z})=0$. This proves orthogonality on every surviving branch.

Bob can refine each $F_l$ to rank-one effects within its support while preserving the single complex cross-overlap equation of the remaining pair. After trace normalization, the convex slice has at most three real affine constraints. A positive extreme point of rank two or higher has a nonzero Hermitian perturbation on its support satisfying the homogeneous constraints and therefore cannot be extreme. A finite convex decomposition into extreme points gives the refinement. Bob sends its outcome to Alice, who has at most two mutually orthogonal pure conditional vectors and reads the label locally. The proof gives finite exact protocols, including the zero-weight arc endpoints. [Detailed refinement argument](README.md#when-bob-can-finish-with-one-reply)

Run `python3 check_correlated.py` for an exact, noncommuting example checking both first outcomes and all six exclusions. The small-angle triple at the end of the [tag calculation](product-tags.md) falls in this positive-product case. The joint measurement resolves it despite the failure of the tag-only step.

## Scope of the reduction

The common factorization is a real restriction on the input. For example, the four-dimensional clock $D=\operatorname{diag}(1,i,-1,-i)$ and cyclic shift $X_4$ give an orthogonal triple $I,D,X_4$. Their commutator is $iI_4$ for the forward shift. A product-unitary commutator would be a tensor product of two qubit commutators, each of determinant one. A scalar tensor product requires both factors scalar, and the only scalar special-unitary qubit matrices are $\pm I$. The scalar $iI_4$ is therefore impossible even after simultaneous conjugation or phase changes. The shift connects the entire simple eigenbasis of the clock, so this triple has no common reducing plane either. This particular Weyl example is already distinguishable by a generalized-Bell protocol. It delineates the representation assumptions in the arguments here. [Wang et al.](https://arxiv.org/abs/1703.08773)
