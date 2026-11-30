# Admissibility of the class-nine quotient

Let $Q=U'/\gamma_{10}(U')$, of order $2^{256}$. The [derived-input test](class9_weight2.md) and [mixed test](class9_mixed.md) establish the pair law whenever at least one input has zero marked parity. The [marked-input verifier](class9_marked_probe.g) below handles the remaining pairs and proves
\[
                 |G_4/\gamma_{10}(G_4)|=2^{256}.
\]

## Normalize the nonzero marked inputs

A square-one input of nonzero marked parity has a single marked generator in its linear component. Through class three, its quadratic offset is a bracket of that generator with some linear vector. This follows by expanding the square through degree three in the class-three augmentation algebra: if the linear part is $X_i$ then the degree-two terms must commute with $X_i$, and the homogeneous degree-two centralizer is spanned by $X_iX_j+X_jX_i$. Conjugation by a product of a subset of the other three marks cancels the offset.

First normalize one input by simultaneous conjugation. If the two inputs have the same parity, the second can then be written as a normalized input conjugated by one of the eight selected products of the other marks. If the parities differ, use the [single-mark partial conjugations](rank-three-marking-maps.md) on $Q$ to normalize both. A partial conjugation changes the quadratic component only of elements having the changed mark in their linear component. Thus the normalization of the second input preserves the first one's normalization. These substitutions are automorphisms of $Q$, and their action on $\gamma_9(Q)$ is trivial because they are the identity modulo $\gamma_2(Q)$. Marking permutations allow one representative of each parity type in the computation: vanishing is established in $Q$ itself, so it transports through such permutations before any central quotient is taken.

## Affine square and defect equations

A normalized input is $m u$ with $m$ the corresponding mark and $u\in\gamma_3(Q)$. Only its prefix through weight six is needed: changing an input by an element of $\gamma_7$ changes the commutator in weight at least eight, which leaves the square of a weight-two commutator unchanged in class nine. For each cubic prefix the verifier forms an actual group product $a$ of the eight cubic direction pivots. This is important because a product of two cubic coordinates can contribute to weight six. A general prefix over it is $m a k$ with $k$ taken in $\gamma_4/\gamma_7$. That quotient has 86 coordinates from weights four, five and six.

The necessary square equation through weight seven is affine linear in these 86 coordinates. Indeed
\[
       (m a k)^2=(m a)^2 k^{m a}k,
\]
and $k^2$ starts in weight eight. Conjugating $[k,m]$ by $a$ changes it only in weight eight or higher, so the square correction through weight seven is computed by $[k,m][k,a]$. The verifier checks the square bounds on the polycyclic generators of $\gamma_3$ and $\gamma_4$, which suffice by the commutator weight bounds. Each mark gives eight feasible cubic slices and 53 affine directions in each slice. Every possible square-one prefix in $Q$ or in a central quotient over the exact class-eight group occurs among them.

At fixed cubic slices and relative conjugator, varying an input by one of these high directions changes the commutator in $\gamma_5$. Any term involving two such variations lies in $\gamma_8$ or higher in the commutator and does not affect its square. To see this, expand each commutator using $[uv,w]=[u,w]^v[v,w]$ and $[u,vw]=[u,w][u,v]^w$. Through weight seven each correction is linear in the single high variation. Also $\gamma_5$ is elementary abelian and $[\gamma_2,\gamma_8]=1$ in class nine. Thus the potential defect $[x,y]^2$ is jointly affine in the high coordinates, and its origin and single-direction values determine it. This applies regardless of whether a particular prefix lifts to a square-one element in the full class-nine quotient.

The verifier checks that every computed defect lies in $\gamma_8$, and then restricts the affine space by the linear condition that the defect vanish in the exact class-eight quotient. This is necessary for any actual square-one pair, even in a central quotient of $Q$, because the exact class-eight group satisfies the pair law. Gaussian elimination gives an affine slice on which only the degree-nine defect remains to be tested.

## Results

The same-parity check covers 512 strata and 54,784 origin or direction evaluations. The distinct-parity check covers 64 strata and 6,848 evaluations. In all 576 strata the degree-nine defect is identically zero on the affine slice cut out by the class-eight condition. Thus the potential defect is zero for every actual square-one pair of nonzero parities. The calculation also covers newly created square-one elements in central quotients of $Q$.

Together with the derived-input and mixed tests, this proves that $Q$ is admissible. It is a class-nine quotient of $G_4$. Conversely every finite image of $G_4$ factors through $U'$, so its class-nine images factor through $Q$. The quotient $G_4/\gamma_{10}(G_4)$ is finite since its nine lower-central factors are finitely generated elementary abelian groups. The two bounds identify it with $Q$.

With the GAP and ANUPQ setup of the [finite-image calculation](finite-images.md), run `Read("class9_marked_probe.g");` from this directory to reproduce the marked-input proof.

An [independent normalization](mark-prefix-normalization.md) moves square-one inputs to marked cosets modulo the fifth lower central subgroup and checks 131,072 same-parity products directly.
