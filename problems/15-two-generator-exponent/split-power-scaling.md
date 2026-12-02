# Reducing higher exponents to eight for split class-two kernels

Fix the affine quotient $Q=\operatorname{Mat}_2(\mathbf F_4)\rtimes\mathrm{SL}_2(4)$. As in [the rank test](extension-test.md), good elements are the invertible matrices in the additive base; all other 2-elements are bad. The maximum order of a 2-element in $Q$ is four, and a 2-element with a good power must itself be good.

**Theorem.** In the split class-two construction $E=K\rtimes Q$, where $K$ is a finite 2-group of class at most two, existence of the proposed rank separation for any fixed kernel exponent $2^b$ with $b\ge3$ is equivalent to existence for kernel exponent eight. This gives a finite membership problem at exponent eight. The equivalence itself gives no membership verdict.

For exponent $2^b$, the separation requires every 2-element of maximum order to lie above a good matrix. The maximum must be greater than $2^b$ because the kernel attains $2^b$. It is at most $2^{b+1}$ since a good matrix has order two. Thus the condition is equivalent to these two tests: every bad lift has order dividing $2^b$, and at least one good lift has order $2^{b+1}$. Right multiplication on the matrix base by an invertible matrix commutes with the left action of $\mathrm{SL}_2(4)$, so we may take the successful good matrix to be the identity matrix $z$ in the additive base.

### A universal finite kernel

Take one generator $x_g$ for each $g\in Q$, with $Q$ permuting the generators by left translation. Write $d=|Q|$ and order these generators once, using the same ordering at every exponent. Let $K_b$ be the free nilpotent group of class at most two on these generators, factored by the relations $x_i^{2^b}=1$ and $[x_j,x_i]^{2^{b-1}}=1$ for $i<j$. It has exponent $2^b$ by the class-two power formula. Conversely a class-two group of exponent $2^b$ satisfies these relations: $[x,y]^{2^b}=1$ and $(xy)^{2^b}=1$ force $[x,y]^{\binom{2^b}{2}}=1$, and the gcd of the two exponents is $2^{b-1}$. Thus the indicated quotient receives a well-defined permutation action by $Q$.

Use commutators $[x,y]=x^{-1}y^{-1}xy$ and normal form $x_1^{a_1}\cdots x_d^{a_d}\prod_{i<j}[x_j,x_i]^{c_{ij}}$. Free integral class-two coordinates obey
$$
(a,c)(a',c')=(a+a',c+c'+\Gamma(a,a')),\qquad
\Gamma(a,a')_{ij}=a_j a'_i \quad (i<j).
$$
Reducing $a$ modulo $2^b$ and $c$ modulo $2^{b-1}$ gives precisely $K_b$: these coordinates themselves define a group by bilinearity, satisfy the presentation, and the generators and commutators recover every coordinate independently.

In $K_b\rtimes Q$ impose $(kq)^{2^b}=1$ for every bad $q$ and every $k\in K_b$, taking normal closure. These relators all lie in $K_b$ and the quotient is still split over $Q$. The membership question is whether $(x_1^* z)^{2^b}$ survives, where $x_1^*$ denotes the generator indexed by the group identity of $Q$. Indeed in any successful split example choose the kernel component $k_0$ of a successful lift over $z$. The assignment $x_g\mapsto g(k_0)$ gives a $Q$-equivariant homomorphism into its kernel, killing the required relators and preserving this target. In the other direction the universal quotient is finite. Every bad lift there satisfies the required law (every kernel element lifts to $K_b$), and a surviving target gives a good lift of order exactly $2^{b+1}$. Its square then forces the exponent of the quotient kernel to be exactly $2^b$ as well.

### A common subgroup for the power relations

Put $s=2^{b-2}$. Within $K_b$ take the subset of normal forms with coordinates $(sA,(s/2)C)$. Both $A$ and $C$ are recorded modulo four. Because $s^2$ is divisible by $2^{b-1}$ for $b\ge3$, the cross term vanishes on this subset. It is an abelian subgroup $D_b\cong(\mathbb Z/4)^{d+\binom d2}$.

The action of $Q$ on $D_b$ permutes the $A$ entries and permutes the $C$ entries with the sign resulting from reversing a commutator. Reordering the powers of the generators produces only multiples of $s^2$ in the central coordinates, so no additional term survives. Conjugating by $x_j$ keeps $A$ fixed and adds to $C$ twice the signed commutator vector of $A$ with the $j$-th basis vector: the unscaled commutator is a multiple of $s$, while a $C$ unit corresponds to $s/2$. Thus $D_b$ is normal, and these actions in its scaled coordinates are independent of $b$.

Lift a kernel word $k$ to the integral free class-two group. For any $q$ of order dividing four the word $w=(kq)^4$ is in that integral kernel; denote its normal form there by $(a,c)$. Then the relation or target at exponent $2^b$ is $w^s$. In the $D_b$ coordinates it is
$$
\bigl(a,\;2c+(s-1)\Gamma(a,a)\bigr)\pmod 4,
$$
because the unscaled central coordinate is $s c+\binom{s}{2}\Gamma(a,a)$. All bad relators and the target belong to $D_b$. Their normal closure (for the relators only) is their additive span enlarged by the conjugation actions just described. Running over the same integral words $k$ covers all kernel words at every exponent, independently of which representatives coincide after reduction.

At $b=3$ the coefficient $s-1$ is $1$ modulo four; for every $b\ge4$ it is $-1$. The additive isomorphism $(A,C)\mapsto(A,-C)$ carries all exponent-eight relation vectors and the target to their counterparts for $b\ge4$, since $-2c=2c$ modulo four. It commutes with signed permutations and with the conjugation shears, whose increments have order at most two. It therefore identifies the entire normal relation spans and preserves target membership. This proves the claimed equivalence. The [exponent-four kernel calculations](split-class-two.md) concern $b=2$, outside the scaling range.

The [exponent-eight computations](local-test/split-eight/README.md) check the order-32 and order-96 local groups, and one permutation model of the full quotient. Before symmetry reduction the universal test has 117,972,480 scaled coordinates over the integers modulo four.

### An exact odd-order symmetry reduction

Choose $h\in\mathrm{SL}_2(4)$ of order five. The automorphism
$$
(A,s)\longmapsto (hAh^{-1},hsh^{-1})
$$
of $Q$ fixes both the group identity and the identity matrix $z$ in the additive base. It preserves the good and bad classes. Permute the regular kernel generators by this automorphism, obtaining an order-five symmetry $\tau$ of the scaled coordinate group $D_3$. The relation span $J$ is stable under $\tau$; the target $d=(x_1z)^8$ is fixed. Replacing $D_3$ by $D_3/(1-\tau)D_3$, and testing membership in the image of $J$, gives an equivalent verdict. Indeed if $d=j+(1-\tau)v$, summing five translates gives $5d=\sum_{i=0}^4\tau^i j\in J$; multiplication by five is the identity over $\mathbb Z/4$. The reverse implication follows by projection.

There are exactly 80 fixed generator indices. The order-five matrix has an irreducible quadratic minimal polynomial over $\mathbf F_4$, so its commuting matrix algebra is $\mathbf F_{16}$ (the image of any cyclic basis vector determines a commuting endomorphism). The invertible commuting matrices of determinant one are the five field elements of norm one. Thus a commuting additive matrix and a commuting linear group element admit $16\cdot5$ choices. Because the symmetry has odd order, a fixed unordered pair consists of two fixed indices, and stabilizers cannot reverse a commutator orientation. Each signed coordinate orbit consequently gives one free $\mathbb Z/4$ coordinate after projection. With $d_0=15{,}360$ and $u=80$, the exact number is
$$
\frac{d_0(d_0+1)/2+4u(u+1)/2}{5}=23{,}597{,}088.
$$
This count reduces the exact problem; it does not decide target membership.

### Where an order-sixteen witness would have to lie

Suppose a split exponent-eight kernel $K$ of class at most two did achieve the separation. In $K$ let $B$ be generated by the fourth powers of all lifts of bad elements. Each of these generators is an involution or the identity. The bad set is stable under conjugacy, so $B$ is normal in $E$, and it contains $K^4$. In the split quotient $E/B$ the kernel has exponent dividing four and the bad lifts all have fourth power one. The [verified exponent-four obstruction](local-test/free-class-two/README.md) then gives $(kz)^4\in B$ for every good lift $kz$.

An involution-generated group of class at most two has central commutators of order dividing two; collection therefore puts every square in its derived group. Thus $(kz)^8\in[B,B]$. Only bad elements of order four downstairs can contribute to the commutators generating $[B,B]$: the fourth power over a bad involution downstairs is the square of a kernel element, and the fourth power over the identity is also such a square. In a class-two group every square commutes with every involution, so these two kinds of generator centralize $B$. In particular, if the bad order-four norm words commute pairwise, an order-sixteen good lift is impossible.

The kernel must also have a commutator of order four. Otherwise $[K,K]$ has exponent at most two and $k\mapsto k^4$ is a homomorphism by the class-two power formula. For a bad involution $v$, $(kv)^8=k^4v(k^4)=1$ for all $k\in K$. This makes every rank-one translation act trivially on $K^4$, an elementary abelian group. These translations generate the base, so the same eighth-power identity holds for every good translation. This again contradicts separation.

### Fourteen character blocks suffice

The exact calculation can be broken into smaller independent tests. Write $u$ for the order-five matrix above and $\omega$ for a generator of $\mathbf F_4^*$. An abelian group $H$ of order $375$ acts on generator indices by
$$
(i,j,k,l):(A,s)\longmapsto (u^i A u^k\omega^l,\; u^i s u^j),
\qquad i,j,k\bmod5,\quad l\bmod3.
$$
Left and right regular translations of the indices preserve the entire bad relation span. For a left translation, conjugate the quotient element by the translating element as well. Right translations commute with the left regular action. Right multiplication on the matrix columns is an automorphism of the quotient preserving rank. This proves stability under all four factors. The diagonal order-five subgroup generated by $(1,-1,-1,0)$ fixes the target.

Work over $O=(\mathbb Z/4)[X]/(\Phi_{15}(X))$, with $\zeta$ the image of $X$. Extension of scalars is exact here: $O$ is free with basis $1,\zeta,\ldots,\zeta^7$, and the constant-coordinate projection recovers an original membership equation. For each $1\le j<15$ the element $1-\zeta^j$ is a unit, since the roots of $\Phi_{15}$ modulo two all have exact order fifteen. The usual character projectors
$$
e_\chi=375^{-1}\sum_{g\in H}\chi(g)^{-1}g
$$
are consequently orthogonal and sum to one by the finite geometric series identity. Original target membership is equivalent to membership of each $e_\chi d$ in $e_\chi(O\otimes J)$. Characters nontrivial on the diagonal subgroup have zero target.

The 75 remaining characters are indexed by $b,c\bmod5$ and $e\bmod3$, taking value $\zeta^{3((b+c)i+bj+ck)+5el}$. The automorphisms $\zeta\mapsto\zeta^m$ for $m$ prime to fifteen permute these tests while preserving the integral data, leaving 14 representatives. Each signed orbit of basis coordinates contributes one free $O$-coordinate exactly when the character is trivial on its stabilizer. Indeed odd-order stabilizers have trivial sign action; averaging a representative over the orbit with the character weights gives an eigenbasis on every compatible orbit. The block dimensions can therefore be computed by ordinary character-weighted fixed-point counts (equivalently, summing this orbit criterion over orbits). A permutation fixing $f$ generator indices fixes $f(f+1)/2$ linear and unordered-pair coordinates together. The fixed-index counts for the 375 group elements are

| Fixed indices | 0 | 5 | 60 | 80 | 15,360 |
|---:|---:|---:|---:|---:|---:|
| Number of group elements | 240 | 104 | 14 | 16 | 1 |

The largest block has **314,804 coordinates over $O$**. The 75 block dimensions sum to 23,597,088, as required by the diagonal-subgroup count. These are dimensions of ambient systems, not ranks of relation spans. [Exact matrix and cyclotomic calculation](local-test/split-eight/character_blocks.py) · [All 14 dimensions](local-test/split-eight/character-blocks.txt)

### Two blocks remain after applying certified relations

The target has order dividing two in $D_3$. Its character projections can therefore be tested first in the binary space of doubled coordinates. The [matched-cover calculation](local-test/split-eight/covers/README.md) produces 3,235 independent relations in a 3,403-dimensional binary space, all consequences of actual bad powers. Fourier projection of the target modulo this subspace gives zero at 69 of the 75 compatible characters. Each zero is conclusive for that projected target. The six nonzero residues are tests still needed.

To state the reduction over a single coefficient ring, take the unramified degree-four extension $O_0$ of $\mathbb Z/4$ with residue field $\mathbf F_{16}$, and choose a primitive fifteenth root of unity lifting the primitive element used in the binary calculation. Equivalently use the factor of $O$ corresponding to this residue-field embedding: $\Phi_{15}$ has two coprime irreducible quartic factors modulo two and their unique coprime lifts give the two factors over $\mathbb Z/4$. The ring $O_0$ is free and faithful over $\mathbb Z/4$, so it suffices by itself. Projectors on elements of order two use only the residues of their coefficients modulo two. The Frobenius automorphism acts on characters by doubling their indices. The six residues are precisely its two orbits represented by $(0,0,1)$ and $(1,0,1)$.

Thus the original target belongs to the full normal relation span **if and only if** both of these two projections belong to their full projected relation spans. The initial ambient ranks for these two representatives are 314,726 and 314,640 over $O_0$. The [Steinberg projection and signed-trace calculation](local-test/split-eight/covers/README.md) eliminates three direct summands of the second block, reducing its rank to **139,860**. The first block remains at **314,726**. These direct summands are free over the unramified coefficient ring, and the target vanishes in each eliminated summand by the checked even relations. In particular a single verified nonmembership in either block would give the finite counterexample. The six residual values computed using the smaller span do not establish such a nonmembership. [Binary input relations and Fourier replay](local-test/split-eight/covers/fourier.py) · [Projected values](local-test/split-eight/covers/fourier-result.txt)

There is a further consequence for the group words. In any split construction satisfying the bad-power laws, fix a kernel element $k$ and write $t_A=(kA)^{2^b}$ for each base matrix $A$, with $b\ge3$. These values lie in the elementary abelian group of central kernel elements killed by two. In the universal calculation all surviving characters have $c=0$, so the target is fixed modulo the true relations by the order-five column group. The diagonal automorphisms $(A,h)\mapsto(sAs^{-1},shs^{-1})$ for $s\in S$ fix the original word at the identity matrix. Their conjugates of the order-five column group generate the simple column group $S$. Thus $t_A$ is the same for all invertible $A$ with the same determinant: use the automorphism on the free indices and quotient first, then substitute $x_g\mapsto g(k)$. All surviving characters are also nontrivial on the scalar column group of order three. Consequently the three values at the three nonzero determinants sum to zero. Setting the value at zero to zero (all singular matrices are bad), the map $A\mapsto t_A$ factors through an **additive map from $\mathbf F_4$** applied to $\det A$. The equality of the higher-exponent tests transports these identities by the same scaled-coordinate isomorphism. The remaining question is whether that additive map can be nonzero.

### The first remaining test is field-linear

For $(b,c,e)=(0,0,1)$ the coefficients are already defined over $R=(\mathbb Z/4)[\omega]/(\omega^2+\omega+1)$, with residue field $k=\mathbf F_4$. Scalar extension to $O_0$ preserves and reflects membership since $O_0$ is free over $R$. The independently checked even relations reduce the doubled-coordinate space of this block to dimension three over $k$. This permits a field calculation for the entire test, including the eighth powers that initially have odd coordinates.

Let $n=314{,}726$, take the computed quotient map $H:k^n\to k^3$ on doubled coordinates and lift its entries to a matrix $L$ over $R$. Choose three independent pivot columns. Modulo the known even relations, a ring row $x$ is represented exactly by $Lx$ and the residues of its nonpivot coordinates. Indeed a vector killed by this map has all residues zero (use the three pivot columns) and then has form $2y$ with $H\bar y=0$. All actual bad-power relations and the target are killed by doubling in this quotient. For example doubling a singleton order-four relation gives the divided square of a bad cyclic norm, which vanishes in the 82-dimensional linear quotient; the same conclusion follows for arbitrary kernel words by the power formula. Thus their $Lx$ coordinates are even. Reading these three coordinates in $2R\simeq k$ gives a vector in $k^n$. On such vectors addition and multiplication by ring scalars become ordinary $k$-linear operations.

The [sparse row oracle](local-test/split-eight/block001/README.md) puts the target at columns 0 and 212 with coefficient one at each. A deterministic run processed 63,484 relations and reached rank 52,272 before the next row exceeded its fill limit. The target is outside this particular span; this gives no verdict for the full block. The other representative still requires its own membership test.

The [kernel-input theorem](good-power-inputs.md) reduces the good powers to quadratic functions on 13 binary variables per determinant and proves that any split class-two witness over this quotient can be realized with an exponent-eight kernel on at most 8,192 generators.

A [free presentation argument](nonsplit-power-scaling.md) establishes the exponent equivalence for arbitrary class-two kernel extensions.
