# Restrictions on a smallest mixed-order witness with a 2-group kernel

In the [minimum-order reduction](mixed-fusion.md) write $N=H'$ and $H=N\rtimes(A\times C)$, with $A$ an abelian 2-group and $C$ cyclic of odd order. Every nonidentity element of $C$ acts fixed-point-freely on $N$, and $x^N\subseteq x^A$ for each $x$. The [odd-kernel theorem](mixed-large-prime.md) leaves kernel characteristic two. Here $N$ would need derived length three.

We prove two necessary conditions: **$64\mid |A|$**, and **no Mersenne prime divides $|C|$**. In particular seven is excluded. Together these raise the bound for a smallest mixed-order witness to **335,544,320**. The unrestricted lower bound remains 65,536.

## Small degree ceiling

Suppose $|A|\le32$. The [restriction-norm test](computation/restriction-obstruction.md) implies that the square of every irreducible degree of $N$ divides $|A\times C|$. Thus the degrees on $N$ are at most four. Put $D=N'$ and $W=D'=H'''$. By minimum order $W$ is the unique minimal normal subgroup of $H$. It is elementary abelian and centralized by $N$: the fixed points of the normal Sylow 2-subgroup on this module form a nonzero $H$-invariant space.

A nonlinear irreducible of $D=N'$ cannot be invariant under $N$, by the [cyclic-center argument](prime-power.md) applied inside the 2-group $N$. Its orbit therefore has size at least two. Clifford theory and the degree ceiling on $N$ show that every nonlinear irreducible of $D$ has degree two and orbit size two. The Isaacs–Passman theorem gives either an abelian subgroup of index two in $D$ or $|D:Z(D)|=8$. Fix a prime-order $c\in C$ of order $q$; the fixed-point-free kernel bounds already give $q\ge5$. If the abelian index-two subgroup is unique it is characteristic, contrary to coprime fixed-point lifting on its quotient of order two. Two distinct such subgroups have central intersection of index four since they generate $D$. The center index would then be four in this nonabelian group, again incompatible with a free action off the identity on that quotient. [Isaacs and Passman, Theorem C](https://msp.org/pjm/1965/15-3/pjm-v15-n3-p14-p.pdf)

We therefore have $|D:Z(D)|=8$, forcing $q=7$ by orbit counting. Write $Z=Z(D)$. The action on the seven nonidentity elements of $D/Z$ is transitive, so they are involutions and this is an irreducible binary $\langle c\rangle$-module. The normal 2-group $N$ centralizes that section (its fixed subspace is nonzero and $c$-stable).

In fact $N$ centralizes $Z$ as well. Write its character group additively. For every $\lambda\in\widehat Z$ nontrivial on $W$, its $N$-orbit has at most two elements: some irreducible of $D$ above it detects $W$, and the central character is determined by that row. If the orbit is nontrivial, the stabilizers of $\lambda$ and $\lambda^c$ are distinct subgroups of index two in $N$. Otherwise their common stabilizer is $c$-invariant, impossible on the quotient of order two. We can therefore switch either of the two orbits while fixing the other character. If the displacement at $\lambda$ is $r\ne0$, the two possible individual displacements are $r$ and $r^c$. They are distinct since $c-1$ is invertible on $Z$ and hence on its dual. Also $\lambda+\lambda^c$ is nontrivial on $W$: $W$ is elementary abelian and $c$ has no nontrivial fixed character there. Its orbit contains displacements $0,r,r^c$, contradicting the two-element bound. All characters nontrivial on $W$ are thus fixed; these generate $\widehat Z$ since differences within a single restriction fiber generate the annihilator of $W$. This proves the assertion.

Now $[D,N]\le Z$ and $[Z,N]=1$. Hence $\gamma_4(N)=1$, incompatible with $N''\ne1$. This excludes $|A|\le32$.

## A fixed-point-free conjugation argument

There is a second obstruction independent of the degree ceiling. For a prime $q\mid |C|$, set $S=\langle2\rangle\subset(\mathbb Z/q)^\times$. Suppose **no two distinct members of $S$ sum to a member of $S$**. The same property holds in each multiplicative translate of $S$.

Choose simple summands generating $N/\Phi(N)$ under $c$. For each, take a minimal $c$-invariant subgroup $U$ mapping onto that summand. The head $U/\Phi(U)$ maps isomorphically onto the summand: if the kernel were nonzero, Maschke's theorem would give a proper invariant complement whose preimage still surjects onto the summand. For a primitive $u\in U$ its $c$-orbit generates $U$, so any $a\in A$ taking $u$ to a $U$-conjugate normalizes $U$. The primitive fusion calculation in [part 1 of the odd-kernel proof](mixed-large-prime.md) applies in characteristic two as well. In its notation $V=U/\Phi(U)$ is a single field line, $L_2$ consists of copies of its cyclic module type, and the alternating bracket has Frobenius terms with indices $i\ne j$ and $2^i+2^j=1\pmod q$. Here the field degree is exactly $\operatorname{ord}_q(2)$, so these powers are distinct. The sum hypothesis precludes every such coefficient. Thus $L_2=0$, whence $U'=1$ by nilpotence and reduction modulo two.

We next show that $M=\langle U^N\rangle$ is abelian. Write $U=\langle u^{c^i}:0\le i<q\rangle$ and use right conjugation notation. Every $u^n$ belongs to $u^A$, so it commutes with $(u^n)^{c^j}$ for $0<j<q$: the corresponding pair for $u$ lies in the abelian $U$, and $A$ commutes with $c$. Conjugating back gives
$$
 [u,(u^{c^j})^{n^{c^j}n^{-1}}]=1.
$$
The map $n\mapsto n^{c^j}n^{-1}$ is bijective: equal images imply their quotient in the domain (in the order $n_2^{-1}n_1$) is fixed by $c^j$. Thus the $N$-normal closures of distinct $c$-orbit generators commute. The product of all $q$ generators is $c$-fixed in the abelian $U$ and hence is one. Each generator's normal closure therefore lies in the product of the others and commutes with itself. This proves that $M$ is abelian.

[Lean](lean/LangFusion.lean) checks surjectivity of the displayed map and the implication that the two normal closures commute. The use of this implication across the cyclic orbit and the subsequent weight argument are written proofs.

As an abelian $\mathbb Z_2[\langle c\rangle]$-module, $U$ has just one isotypic component since its head is simple (use the coprime idempotents and reduction modulo two). The same is true of its normal closure $M$: each $u^n$ is $u^a$, and the $c$-span of $u^n$ is the isomorphic copy $a(U)$ lying inside $M$. The various $M$ obtained from the generating summands generate $N$. Two with different cyclic-module types commute because their commutator lies in their intersection, which is trivial.

For three abelian normal subgroups $M_1,M_2,M_3$ of the same type, their product has class at most three. Pair commutators lie in both inputs, are biadditive, and triple commutators lie in all three inputs and are triadditive. For instance, every bracket on four generators repeats an input subgroup and vanishes; the group commutator identities then give the trilinear Jacobi identity in weight three. Extend these multilinear maps over the unramified splitting ring of the odd roots of unity, which is faithfully flat over $\mathbb Z_2$. Each input and each intersection has weights in the same translate of $S$. Thus a nonzero pair bracket requires equal input weights $i,i$ and has weight $2i$. A further nonzero bracket would require a third input of weight $2i$. Jacobi kills this triple because both cross brackets of weights $i$ and $2i$ vanish. Therefore all triple commutators of the generating normal subgroups vanish, making $N$ of class at most two. This contradicts derived length three.

In particular, if $q=2^f-1\ge7$ is prime, $S$ consists of the $f$ individual binary place values from $1$ through $2^{f-1}$. The sum of two different ones is smaller than $q$ and has two set bits, so the obstruction applies.

## Consequence for order

The [Frattini and lower-central section count](mixed-large-prime.md#4-size-of-a-surviving-mixed-witness) gives $|N|\ge2^{5f}$ for $f=\operatorname{ord}_q(2)$. We have excluded $f\le3$: the only possible $q\ge5$ at $f=3$ is seven. Hence every surviving mixed minimum has order at least $q\,2^{5f+6}\ge5\cdot2^{26}=335{,}544{,}320$. No witness at this order is known here.
