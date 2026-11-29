# Why scalar labels on 3,072 cosets suffice

This argument explains the scope of the finite certificate in [cosets.py](cosets.py) and [its recorded sampled run](c5-sampled.txt). It excludes the rank condition of [the extension test](../extension-test.md) for **every finite abelian 2-group kernel**, including nonsplit extensions. The conclusion applies to this proposed family of counterexamples.

Write $Q=V\rtimes S$, where $V$ is the additive group of two-by-two matrices over $\mathbf F_4$ and $S=\mathrm{SL}_2(4)$ acts by left multiplication. A good element belongs to $V$ and is invertible as a matrix. Call every other element of 2-power order bad, including the identity. The 2-exponent of $Q$ is four. Indeed an element above a nontrivial involution $h$ of $S$ squares to $(1+h)v$, a matrix of rank at most one, and this square can be nonzero. Its odd powers are outside $V$. A 2-element with a good power must therefore itself be good.

## Reduction to exponent four

Suppose $E$ is a finite extension by an abelian 2-group $A$, and every element attaining the 2-part of $\exp(E)$ has a power projecting to a good element. We may choose an attaining element $x$ of 2-power order; the rank condition concerns these elements. Right multiplication by an invertible matrix in $V$ commutes with the action of $S$ and changes the quotient identification so that $x$ projects to the identity matrix $z$ in the additive base.

Write $\exp(A)=2^b$. For $A=1$ the order-four elements of $Q$ already rule out the condition. In general the maximum order of a 2-element of $E$ is greater than $2^b$, since a kernel element attains $2^b$ and projects to the identity of the group. Since $x$ projects to an involution, its order is exactly $2^{b+1}$. Every lift of a bad element is a 2-element and has order at most $2^b$. In particular $b\ge2$, since $Q$ contains bad elements of order four.

The action of $Q$ on $2^{b-1}A$ is trivial. For a bad involution $q$, write $y$ for a lift. For every $m\in A$, both $y$ and $my$ have $2^b$-th power one. Expanding the power and using the abelian kernel gives $2^{b-1}(1+q)m=0$ in additive notation. Thus $q$ fixes $2^{b-1}A$, an elementary abelian group. Rank-one base matrices generate $V$, and transvections generate $S$. Both are bad involutions.

Factor out the characteristic subgroup $A[2^{b-2}]$ of elements killed by $2^{b-2}$. Denote the resulting groups again by $E,A$. Now $A$ has exponent four. Before factoring, every lift $y$ of a bad element had $y^4$ in the kernel of order at most $2^{b-2}$; thus every such lift now has fourth power one. The element $x^2$ originally had order $2^b$ and now has order four. Hence $t=x^4$ has order two in $2A$. Multiplication by $2^{b-2}$ on representatives identifies this new $2A$ equivariantly with the original $2^{b-1}A$. In particular $t$ is central in $E$.

## An odd point stabilizer preserves the witness

Take $T\le S$ cyclic of order five and let $H$ be its full preimage in $E$. Projection identifies $H\backslash E$ with $T\backslash Q$, of size $15360/5=3072$. There is a homomorphism $\chi:H\to\mathbb Z/4$ with $\chi(t)=2$. To see this, decompose the finite abelian group $A$ into cyclic summands. Because $t$ is nonzero in $2A$, projection onto one order-four coordinate gives a homomorphism $f:A\to\mathbb Z/4$ with $f(t)=2$. Sum the five conjugates of $f$ under $T$. The result is an invariant character with value $5\cdot2=2$ on $t$. Schur–Zassenhaus splits $H=A\rtimes T'$ with $T'\cong T$. Extend the invariant character by setting it equal to zero on $T'$. Invariance makes this extension a homomorphism.

Use the three Cayley generators of [cosets.py](cosets.py), with first generator $z$, and choose lifts $s_j$ to $E$, using $s_0=x$. For each vertex $u$ of $H\backslash E$ choose a representative $d_u\in E$. Assign to the directed edge $u\xrightarrow{j}u s_j$ the label
$$
\chi(d_u s_j d_{u s_j}^{-1})\in\mathbb Z/4.
$$
The character's argument belongs to $H$. Summing labels along a word telescopes to the character of the corresponding product with the two endpoint representatives inserted. A closed path labeled by the fourth power of a lift of a bad element therefore has sum zero. The four-edge path labeled by $z^4$ has sum $\chi(d_u t d_u^{-1})=2$ at **every** starting vertex, since $t$ is central.

Adding a vertex potential at the final endpoint of each edge and subtracting it at the initial endpoint preserves closed path sums. Choose potentials recursively along a spanning tree to set its labels to zero. This leaves one unknown coordinate per off-tree edge. The fourth-power paths for the bad elements impose homogeneous linear equations over $\mathbb Z/4$ on these coordinates. The target paths all have equal sums, giving additional homogeneous equations when the fixed-target option is used. If the target row lies in the span of the imposed rows, its sum must vanish for every assignment of labels. This contradicts its required value two. Membership in the span of any subset of these rows suffices.

The recorded run has 6,145 off-tree coordinates. Its deterministic sample reaches the vanishing verdict after 7,000 sampled rows. Every sampled row comes from an actual bad-element path. Sampling affects the time needed to find membership; a positive membership decision is exact.

## Scope for nonabelian kernels

Suppose instead that an extension satisfying the rank condition has a kernel $A$ of class at most two and exponent four. The argument on element orders still gives $|x|=8$, $x^4\ne1$, and fourth power one for every bad lift. The preceding exclusion applied to $E/[A,A]$ implies $x^4\in[A,A]$: otherwise the quotient retains the order-eight lift, all bad lifts still have fourth power one, and its abelian kernel has exponent dividing four. For the last implication, every lift of a bad 2-element in the quotient is the image of such a lift in $E$.

In this class-two case $[A,A]$ is elementary abelian and central in $A$. Indeed commutators have exponent dividing four and the class-two fourth-power formula forces their sixth powers to be one. A nonzero witness inside $[A,A]$ vanishes under every abelian character of $A$ and under every character of $H$ restricted to $A$. The scalar path certificate therefore leaves these class-two kernels open.
