# A ninth-layer test for the possibility of class ten

Let $D$ be the finite residual of $G=G_4$ and $M=G/D$, its largest finite image. Write $r_i=\log_2|\gamma_i(M)/\gamma_{i+1}(M)|$. The ninth rank belongs to $\{24,26,27,28,29,30,32\}$. **If $r_{10}>0$, then $r_9=32$.** Consequently, if $G$ is finite, its order exponent belongs to
$$
\{248,250,251,252,253,254,256\}\quad\text{in class nine},\qquad
\{257,258,\ldots,268\}\quad\text{in class ten}.
$$
The [class-nine admissibility proof](class9_marked.md) now gives $r_9=32$. The sole surviving class-nine order is $2^{256}$, and only the 47 candidate kernels contained in the top remain. The [class-ten pair-law check](maximal-finite-image.md) subsequently gives $r_{10}=12$ and identifies the upper cover itself as the maximal finite image. Finiteness of the universal group remains open. The broader table below records the implications of the marking symmetries alone.

## A word in the four marks

For a string $i_1\cdots i_9$ use the left-normed commutator in the corresponding marks, numbered $1,2,3,4$. Let $w$ be the product of the five commutators in the displayed order:
~~~
123241342   123412431   123413243   123413423   123414324
~~~
Then $w\notin\gamma_{10}(G)$ if and only if $r_9=32$. In particular a proof that $w\in\gamma_{10}(G)$ would give class nine for the largest finite image, even if $G$ were infinite. The verified class-nine cover is such an admissible model and certifies that $w$ survives. The existing admissible model of order $2^{248}$ kills $w$. Of the 255 possible one-dimensional extensions in the class-nine cover, 128 retain the specific nonzero coordinate 182. Certifying the full pair law for even one of those order-$2^{249}$ groups would therefore force $|G/\gamma_{10}(G)|=2^{256}$ by marking symmetry.

## The kernel and its marking action

Use the marked surjections $U\twoheadrightarrow M\twoheadrightarrow A$ from the [central quotient calculation](central-marked-kernel.md), with upper and lower orders $2^{268}$ and $2^{248}$. Set $B=\ker(U\to A)$, $T=\ker(U\to M)$ and $Z=\gamma_{10}(U)$. Here $T\subseteq B\subseteq\gamma_9(U)$, $Z\subseteq B$, and $\gamma_9(U)$ is elementary abelian. The binary dimensions of $B$, $B/Z$ and $Z$ are respectively 20, 8 and 12. Write $S=(T+Z)/Z\subseteq B/Z$. Since $U$ has ninth rank 32, $r_9=32-\dim S$.

The mark permutations and the substitution conjugating one mark by another while fixing the rest act by automorphisms on $U$ by the [presentation check](rank-three-marking-maps.md). They also act on $G$ by universality and on $M$ since $D$ is characteristic. Both routes from $U$ to $M$ agree on the four marks, so $T$ is invariant. They preserve $B$ as well: the subgroups defining it are permuted by changes of marking that permute the normal closures of the individual marks.

The [GAP verifier](residual_module_action.g) constructs bases of successive lower central factors from simple marking commutators. Bracketing a representative with a mark in the next factor depends only on the current factor coordinates. This permits propagation using only an independent basis at each step. In degrees nine and ten the chosen words form a basis of the elementary abelian group $\gamma_9(U)$. Evaluating these same words on the changed marking gives the full action on $B$. The calculation uses polycyclic generators of $B$ as coordinates; encode a binary vector by the integer with those coordinate bits. The coordinates $1,2,\ldots,128$ (powers of two) give a basis modulo $Z$, and $256,512,\ldots,524288$ give its central part.

On $B/Z$ the transposition $(12)$ and the change of marking $(1,2,3,4)\mapsto(2,3,4,1)$ send the eight basis vectors to the following respective rows of integer encodings.
~~~
2   1   8   4   16  48  64  192
10  48  2   16  192 64  1   4
~~~
The [binary calculation](residual_module_bounds.py) finds exactly eight invariant subspaces, with dimensions $0,2,3,4,4,5,6,8$. It closes each vector under the two matrices and takes all sums of the resulting cyclic subspaces. Every invariant subspace occurs as such a sum. Every nonzero invariant subspace contains all three coordinates $95,182,233$; these and zero form a plane.

If $S\ne0$, choose an element of $T$ whose image in $B/Z$ is 95. Conjugating mark two by mark three and fixing the other marks changes this element by the vector 2048, independently of the lift because this substitution fixes $Z$ pointwise. Invariance of $T$ puts 2048 in $T$. The permutation orbit of 2048 spans all of $Z$, so $Z\subseteq T$ and $r_{10}=0$. The [word verifier](ninth_gap_witness.g) identifies $w$ with coordinate 182 modulo $Z$. Its image vanishes in $M/\gamma_{10}(M)=G/\gamma_{10}(G)$ precisely when $182\in S$, equivalently $S\ne0$. This proves the word test and the rank restrictions.

## A list of 54 marked groups

These restrictions give an explicit list of 54 candidates for the largest finite image $M$. If $S=0$, the kernel $T$ is contained in $Z$. The same orbit-and-sum enumeration on its 4,095 nonzero vectors gives 47 permutation-invariant subspaces, including zero and $Z$ itself. If $S\ne0$, then $Z\subseteq T$ and $T$ is exactly the preimage of $S$ in $B$, giving seven further candidates. Each basis printed by the verifier specifies a subgroup of the elementary abelian $B$ via the GAP polycyclic coordinates. Taking the corresponding quotient of $U$ specifies the four-marked group. The list bounds the possibilities; a quotient may introduce involutions. Checking the full pair law in a single listed group would give an admissible lower model, with equality requiring the corresponding upper argument.

## Consequence for the fifth central quotient

With the [marked normal-closure series](central-marked-kernel.md) $R_0=N'$ and $R_{i+1}=[R_i,G]$, the exponent of $|G/R_5|$ is determined by $r_9$.

| $r_9$ | 24 | 26 | 27 | 28 | 29 | 30 | 32 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $\log_2 [G:R_5]$ | 242 | 242 | 243 | 244 | 245 | 246 | 248 |

Indeed $T\subseteq B$, and $U/R_5(U)$ has order $2^{248}$. Its kernel on passage to $G/R_5$ has dimension $\dim(T+(B\cap R_5(U)))-\dim(B\cap R_5(U))$. GAP finds $B\cap R_5(U)=Z+\langle 1,4\rangle$. Thus the loss of dimension is determined by $S$ alone. In particular $|G/R_5|=2^{248}$ if and only if the displayed word survives modulo $\gamma_{10}(G)$. The binary verifier checks the table for each invariant subspace, including the two of dimension four.

## Reproduction

From this folder, with GAP and ANUPQ available, run
~~~sh
gap -x 4096 -q -b -T -c 'Read("ninth_gap_witness.g"); ForceQuitGap(0);' > ninth-coordinates.log
python3 residual_module_bounds.py ninth-coordinates.log
~~~
Pass `--candidates` to the Python command to print the order and kernel basis of every listed marked group.

The [Lean development](lean/GapKernel.lean) proves that a subgroup in the printed binary coordinates, closed under the two permutations and the specified partial conjugation, contains the whole top whenever its projection is nonzero. The GAP basis and its identification with the group are verified separately.

The GAP output gives the actions, the basis expressions for the three nonzero vectors of the common plane and the coordinates of the fifth-step intersection. The wide output setting keeps each coordinate list on one line for the Python reader.

The [class-nine extension checks](class9_gap.md) test families of involution pairs in each of the 255 one-dimensional central extensions of $A$ inside the class-nine cover, including cases where new involutions appear. A separate [derived-subgroup calculation](class9_weight2.md) proves the pair law for two square-one inputs in the derived subgroup of the class-nine cover and of the rank-one extensions under test. Any violation in these candidates would therefore need an input with nonzero marking parity. None of these family checks decides the word test.

The [commutator identity search](ninth_guard_probe.md) and [local external-pair test](local_external_pairs.g) found no ninth-layer defect. In the latter test the subgroup generated by $a,[a,b],c,d$ has 301 liftable fibres over its class-three quotient. Its affine origins and basis shifts supplied 9,476 inputs and 77,034 pair checks with external marks and template partners. The [shifted retraction test](shifted_retractions.g) abelianized the normal closure of $ah$ for five specified involution or identity choices of $h$ in the complementary triple. Each resulting upper quotient had trivial ninth term.
