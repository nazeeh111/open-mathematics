# Excluding the last order-128 kernels for the two-column crown

Write $Q=V\rtimes S$, where $V=\operatorname{Mat}_2(\mathbf F_4)$ and $S=\mathrm{SL}_2(4)$. Suppose $G$ maps onto $Q$ and every maximal-order 2-element lies over an invertible translation. The [outer automorphism scan and reductions](computation/kernel-outer.md) reduce the cases with kernel 2-part at most 128 to three SmallGrp identifiers. Here we exclude all three, **including when the full kernel has odd factors**. Thus the order of such a $G$ is divisible by $256|Q|=3,932,160$.

Use $B$ for a Sylow 2-subgroup above the base containing a maximal lift $x$, $N=N_G(B)$, and $K$ for the intersection of $B$ with the kernel. The normalizer still maps onto $Q$, and $K$ is normal in $N$. In the three cases left by the scan, $\exp K=4$, so $x$ has order eight and all bad lifts that are 2-elements have order at most four. A characteristic section of $K$ on which its inner automorphisms act trivially receives a $B$-action through $V$. Any nonzero image of $V$ has at least sixteen elements, since it is a quotient of the sum of two simple natural $S$-modules. The image of $N$ normalizing such a nonzero base image induces the faithful $S$-action on it.

### A fixed-space test

If that section is elementary abelian of dimension at most four, $B$ acts trivially on it. Otherwise the nontrivial 2-group image has a proper nonzero fixed subspace, preserved by the image of $N$. Its stabilizer in the binary general linear group has a normal 2-subgroup and diagonal factors of dimension at most three, so its order is prime to five. This contradicts the induced $S$-action.

### Dihedral or quaternionic factor

Identifiers 2320 and 2321 have $K=X\times A$, where $X$ is respectively dihedral or quaternionic of order eight and $A$ is elementary abelian of order sixteen. Put $c=K'=\Phi(K)$ of order two, $T=K/Z(K)$ of dimension two, and identify $A$ with $Z(K)/c$. The [GAP audit](computation/kernel-outer-q128-audit.txt) includes direct-product isomorphism checks. We only need the action of $N_1=B N^{(\infty)}$, where the second factor is the terminal derived subgroup. It still maps onto the perfect group $Q$ and contains $x$. It fixes $T$ pointwise: $B$ fixes it by the fixed-space test, and the perfect factor has trivial image in the soluble group $\mathrm{GL}_2(2)$. In addition $B$ fixes $A$ pointwise.

Choose normal-form coordinates $(t,a,z)\in T\oplus A\oplus\mathbf F_2$. The product adds these coordinates, with the extra central term $f(t,t')$ for a bilinear function $f$. Indeed choose lifts of a basis of $T$, collect them in a fixed order, and record the two squares and their commutator in $c$. Every $N_1$-automorphism acts linearly on the underlying binary vector space: it fixes $t$ and $c$, so the identical $f$ corrections cancel on the two sides of the homomorphism equation. Its blocks have the form
$$
(t,a,z)\longmapsto(t,Ha+D t, z+L a+P t).
$$
For lifts $y_v\in B$ of a translation $v$, $H=1$. Inner automorphisms of $K$ change only $P$. Thus $v\mapsto L_v\in A^*$ and, for each $t$, $v\mapsto D_v t\in A$ are additive. They are equivariant for $N_1$, with the induced action on $V$ through $S$: on conjugating the displayed blocks, the fixed $T$ and the trivial action of $v$ on $A$ leave only the natural actions on $L_v,D_v$. If $L$ is zero then the automorphism of every $y_v$ squares to the identity. As $y_v^2\in K$, it belongs to $Z(K)$, of exponent two. This contradicts $|x|=8$.

Suppose $L\ne0$. Its image is all of $A^*$ and is isomorphic to the natural four-dimensional binary $S$-module, because $V$ is a sum of two such simple modules. The $N_1$-action on $A$ therefore also factors through $S$. Fix any transvection $h\in S$ and take a 2-element $y_h\in N_1$ above $(0,h)$. It normalizes $B$, so $B\langle y_h\rangle$ is a 2-group. Every $y_v y_h$ and $k y_v y_h$ with $k\in K$ is a bad lift. Write $\alpha$ for conjugation by $y_v y_h$. The two fourth-power laws give $k\alpha(k)\alpha^2(k)\alpha^3(k)=1$. All four factors have the same $T$-coordinate, so the six central corrections $f(t,t)$ cancel. In the underlying binary vector space this reads $(1+\alpha)^3=0$.

The block from $T$ to the last coordinate in this cube gives
$$
(L_h+L_v H)(1+H)(D_h+D_v)=0,
$$
where $H$ here is the action of $h$ on $A$. It has $H^2=1$. Polarizing the identity in $v$ cancels the constant and linear terms. For $w\in\ker L$ it yields $L_v(1+H)D_w=0$ for every $v$. Surjectivity of $L$ gives $(1+H)D_w=0$. This holds for every transvection, and their common fixed space on the dual natural module $A$ is zero. Thus $D_w=0$.

For any fixed $t$, the map $v\mapsto D_v t$ consequently factors as $F_t L_v$ with $F_t:A^*\to A$ equivariant and binary linear. The quadratic function $u\mapsto u(F_t u)$ is $S$-invariant on $A^*$. It must be zero. Indeed $S$ is transitive on the fifteen nonzero vectors; if the function were one on all of them, its polar form would be one on each pair of independent vectors. The quadratic expansion on the sum of three independent vectors would then give zero, a contradiction. Hence $L_v D_v=0$. Squaring the blocks of $y_v$ now gives the identity automorphism for every translation lift. Once more $y_v^2\in Z(K)$ excludes an order-eight lift.

### The remaining order-128 kernel

For identifier 2325 the audit gives $Z(K)\simeq C_4\times C_2$ with automorphism group of order eight, $c=K'$ of order two, and $T=K/Z(K)$ elementary abelian of dimension four. Here $B$ fixes $Z(K)$ pointwise because a nonzero base image needs at least sixteen elements. It fixes $T$ by the fixed-space test. Every automorphism fixing both sections sends $k$ to $k z(kZ(K))$ for a homomorphism $z:T\to\Omega_1(Z(K))$: it fixes $k^2\in Z(K)$. Inner automorphisms give exactly $\operatorname{Hom}(T,c)$, since the commutator pairing on $K/Z(K)$ has zero radical. The outer image of $B$ thus has binary dimension at most four. Its kernel in $V$ contains a natural column summand after a change of column basis.

Write $x=uy$ where $u$ lifts the removed column and centralizes $K$ (correct a lift inducing an inner automorphism), and $y$ projects to the remaining column. Both are bad and have fourth power one. Their commutator lies in $K\cap C_B(K)=Z(K)$, fixed by $B$. It has order at most two, since $y^2\in K$ commutes with $u$. The class-two product formula gives $x^4=1$, the final contradiction.

### The norm obstruction with a larger elementary direct factor

In the dihedral and quaternionic argument, the rank of the elementary direct factor $A$ can in fact be arbitrary **provided $B$ acts trivially on $Z(K)/c$**. The fixed-space test supplied that hypothesis at rank four. Retain $N_1$ and the same blocks, with $T$ fixed. For each $t\in T$ define the scalar bilinear form
$$
b_t(v,w)=L_v(D_w t)
$$
on the translation module. Equivariance makes this form $S$-invariant even if the entire $N_1$-action on $A$ does not factor through $S$. For a lift of a transvection, its action $H$ on $A$ satisfies $H^2=1$ because its square is in $K$. The polarized cube identity now gives
$$
 b_t(v,(1+h)w)+b_t(w,(1+h)v)=0.
$$
By invariance and $h^2=1$, the second term is $b_t((1+h)w,v)$. The spaces $(1+h)V$ for the transvections span $V$: the two elementary upper and lower unipotents already supply the two row spaces. Hence $b_t$ is symmetric. Its diagonal is an invariant binary **linear** function on $V$, so it vanishes because $V$ has no trivial quotient. This proves $L_vD_v=0$ for every $v$ and rules out the same order-eight witness for this entire family. [Lean proof of the invariant-quadratic step used in the rank-four argument](lean/InvariantQuadratic.lean)
