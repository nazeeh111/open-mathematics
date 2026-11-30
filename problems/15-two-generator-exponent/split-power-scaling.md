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

The [exponent-eight computations](local-test/split-eight/README.md) check the order-32 and order-96 local groups, and one permutation model of the full quotient. The full universal test would use 117,972,480 scaled coordinates over the integers modulo four.
