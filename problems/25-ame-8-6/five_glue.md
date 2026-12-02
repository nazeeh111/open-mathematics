# Obstructions to stabilizer constructions of the rank-five isometry

The [rank-five construction equations](binary-symmetries.md) ask for an isometry $V$ from the eight-dimensional binary logical space to eight physical qutrits. In particular, the ternary state $\rho=VV^\dagger/8$ must have maximally mixed four-site marginals. This condition follows either by tracing out the qubits or by taking the identity logical Pauli in the construction equations.

## Removing one dimension from a two-qutrit code

Let the range of $V$ be an eight-dimensional hyperplane in a nine-dimensional qutrit stabilizer code $C$. If a nonidentity Weyl in the stabilizer has weight at most four, it acts as a fixed nonzero phase on every vector in the hyperplane. Its expectation in $\rho$ therefore violates the flat ternary marginal. Thus every nonidentity stabilizer Weyl has weight above four.

By the stabilizer-projector expansion, $P_C/9$ now has maximally mixed four-site marginals. The rank-one projector $P_C-VV^\dagger$ consequently has the same marginals, because $9I/81-8I/81=I/81$. Its vector would be AME$(8,3)$, which is excluded by the shadow inequalities. This argument also applies to every rank-nine projector whose normalized state has flat four-site marginals, even without a stabilizer representation. [Huber, Eltschka, Siewert and Gühne, section IX](https://arxiv.org/abs/1708.06298).

For this particular shadow inequality, let $F_i$ swap site $i$ between two copies and evaluate the positive operator $\bigotimes_i(I-F_i)$ on two copies of the putative pure qutrit state. The swap identity gives $\sum_{S}(-1)^{|S|}\operatorname{Tr}(\rho_S^2)$. Purity of complementary reductions and the assumed flatness would make this $\sum_{k=0}^8(-1)^k\binom{8}{k}3^{-\min(k,8-k)}=-32/81$, a contradiction.

## Choosing columns from different stabilizer bases

Suppose the eight ternary columns are pure stabilizer states. On a four-site set $S$, a column whose supported stabilizer has dimension $d_S$ has a reduction with largest eigenvalue $3^{d_S-4}$. The sum of the eight reductions is $8I/81$, so positivity forces $3^{d_S}\le8$ and hence $d_S\le1$ for each column.

For a nontrivial Weyl supported in $S$, each column expectation is zero or a cube root of unity, on choosing the Weyl representative of order three. Their sum vanishes precisely when the numbers of the three nonzero values are equal. Thus any projective Weyl line of weight at most four appears in the unsigned stabilizers of either zero, three, or six columns. Within any given cut, the sets of columns for different supported projective lines are disjoint, since $d_S\le1$. It follows that the number of deficient columns on each cut is $0$, $3$, or $6$.

Group the columns by their unsigned stabilizers, with each group drawn from one simultaneous Weyl eigenbasis. Every used basis has a low-weight projective Weyl line because no column is AME$(8,3)$. If only two bases are used, no low line can appear in both, because its total multiplicity would be eight. Each group therefore has an exclusive low line, forcing both multiplicities to be divisible by three. The same argument for a single basis rules it out. For three bases, the only multiplicity partitions for which each basis can participate in a low line of multiplicity three or six are $(1,2,5)$ and $(2,2,4)$.

## A rank-one pencil of ternary graph bases

Take ternary graph bases with quadratic graph matrices $G_t=G_0+t uu^{\mathsf T}$ for $t\in\mathbb F_3$. Diagonal entries are arbitrary since they only add onsite phases. For every balanced cut the cross determinant is affine in $t$, because the matrix changes by a rank-one term. If that affine function is identically zero, the cut is deficient for every column, contradicting the deficiency count above. Otherwise at most one value of $t$ is deficient. Every used $t$ has at least one deficient cut, again by AME$(8,3)$ nonexistence, so its column multiplicity must be divisible by three. Eight columns cannot be obtained this way.

## Logical diagonal test for distinct-basis candidates

Let $G$ be the eight-label group of logical binary Paulis diagonal in the chosen logical stabilizer basis. On a four-set $S$, denote the subgroup of represented logical Paulis by $L_S$. If $|G\cap L_S|=2^h$, the mixed binary-ternary constraints for these diagonal Paulis give a full Fourier transform over $h$ binary eigenvalue bits. Thus for each order-three Weyl supported on $S$, its column expectations must sum to zero in every bin of $2^{3-h}$ columns with fixed eigenvalues. For stabilizer columns each bin has either zero nonzero entries or a number divisible by three. In particular, if $h\ge2$, all eight individual column expectations must vanish.

The [exact enumeration](five_glue.py) computes all 135 logical stabilizer bases. The table counts physical supports on which the preceding $h\ge2$ test forces individual zero expectation for every nonidentity Weyl. A support qualifies when it is contained in at least one four-set passing the test.

| Logical bases | Supports of size 1 | Size 2 | Size 3 | Size 4 |
|---:|---:|---:|---:|---:|
| 22 | 0 | 0 | 0 | 0 |
| 14 | 8 | 12 | 8 | 2 |
| 56 | 8 | 22 | 19 | 6 |
| 42 | 8 | 24 | 24 | 8 |
| 1 | 8 | 28 | 56 | 14 |

All seven logical bases extracted from abelian physical cuts lie in the second row. The unique last-row basis requires each stabilizer column to be individually three-uniform and perfect on 14 oriented four-sets. These are necessary conditions. General rank-eight isometries and more diverse stabilizer-column constructions remain open.

The [catalogue test](five-catalogue.md) excludes both three-basis multiplicities left by the cover test alone. The [odd-dimensional superposition argument](five-channels.md) also excludes individual stabilizer images in 50 of the 135 logical bases.
