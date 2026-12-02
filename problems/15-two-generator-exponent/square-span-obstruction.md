# A determinant obstruction for mixed power relations

In the [nonsplit exponent-eight test](nonsplit-even-relations.md), take an even dependency among bad eighth-power rows. Let $B$ be the binary span in $V=\mathrm{Mat}_2(\mathbf F_4)$ of the squares of its order-four horizontal elements. Define
$$
 D(B)=\operatorname{span}_{\mathbf F_2}\{\det v:v\in B\}\ \le\ \mathbf F_4 .
$$
**For this dependency to reach the identity-matrix target, $1$ must belong to $D(B)$.** More generally, for a sum of dependencies the sum of their determinant spaces must contain $1$. In particular, dependencies formed within individual Sylow 2-subgroups, even when summed across different Sylow subgroups, miss the target. Membership in the full relation span remains open.

## Heisenberg characters and invariant edge weights

For a binary linear functional $l:\mathbf F_4\to\mathbf F_2$ use the [Heisenberg group law](local-test/heisenberg.md) with the cross term $l(\det(a,d))$ for a first column $a$ and second column $d$. It gives a central double cover $J_l$ of $Q$ (the zero functional gives a split direct product). Use the pure odd lifts in the free presentation $F=\mathbb Z*C_3*C_5$ and any lift of the distinguished translation. Restriction to $R=\ker(F\to Q)$ gives a binary character $\chi_l$ on the cycle lattice. This character depends linearly on $l$ when the lifts have central bit zero. A translation lift over $v$ has square bit $l(\det v)$. Every 2-element of $J_l$ is killed by four since the square of a nonbase affine 2-element projects to a singular translation. Moreover all lifts of bad involutions square trivially: a nonbase affine involution has both translation columns in the fixed line of its linear part. Thus the character factors through the [diagonal detector quotient](mixed-subgroup-obstruction.md#the-surviving-seven-dimensional-projection). On the target it takes the value $l(1)$.

If $l$ vanishes on $D(B)$, the preimage of $B$ in $J_l$ has exponent two, hence is elementary abelian and splits over $B$. Projecting this preimage to the central bit along any complement extends $\chi_l$ to a character of the preimage of $B$ in $F$. Use the [free-product graph](mixed-subgroup-obstruction.md#a-detector-on-invariant-cycles) with cycle lattice $R_{\rm ab}$. The translation group $B$ acts freely on its vertices and directed edges. A character of the preimage is a binary cycle functional on the quotient graph by $B$, and can be represented by edge weights there (extend the functional linearly from the cycle space to the edge space). Pulling these weights back gives weights $c_O\in\{0,1\}$ constant on each $B$-orbit $O$ of edges, representing $\chi_l$ on integral cycles after reduction modulo two.

## An orbit count modulo four

For an order-four row let $A=[u^4]$ be its integral linear-coordinate cycle and $a=A\bmod2$. The nonzero translation $t=\pi(u)^2$ fixes $A$ because $u^2$ commutes with $u^4$. On each $B$-orbit $O$, the edges come in pairs $e,te$ with equal integral coefficients. Hence
$$
 \frac{1}{2}\sum_{e\in O} A_e
 \equiv \binom{\mathrm{wt}(a|_O)}2
 =\sum_{\{e,f\}\subseteq O} a_e a_f \pmod2 .
$$
Indeed the parity on the left counts pairs with odd coefficient. If there are $k$ such pairs the binomial coefficient is $\binom{2k}2=k(2k-1)$.

For an even dependency the sum of the raw low-bit tensors $a\otimes a$ is zero, by the [coordinate formula](nonsplit-even-relations.md#dependencies-inside-one-order-four-subgroup). Its off-diagonal entries vanish in the edge coordinates too, by applying the cycle-to-chain inclusion on both tensor slots. Thus the sum of the displayed orbit counts over the order-four rows vanishes on each orbit. Signs or higher multiplicities of rows cause no change to this parity calculation. Weighting the orbit counts by $c_O$ shows that $\chi_l$ kills half the sum of the integral linear coordinates. Short rows were already even and their half coordinates have zero character, by the bad involution square law above. This proves vanishing for every $l$ annihilating $D(B)$. By binary duality, the resulting determinant readout in $\mathbf F_4$ lies in $D(B)$. The target has readout $1$.

## A local extension over the full Sylow subgroup

The same weights give an explicit character on the scaled module $D$ for each fixed $B$. Let $A$ denote the linear coordinates of a member of $D$, read modulo four as an edge cycle using the integral chord basis. Let $P$ be its low-bit symmetric tensor in edge coordinates. Define
$$
 \lambda_B(A,P)=\sum_O c_O\sum_{e\in O} A_e
       -2\sum_O c_O\sum_{\{e,f\}\subseteq O} P_{ef}\pmod4 .
$$
Both terms are additive: the first reads a linear coordinate modulo four and the second reads low bits with coefficient two. On an actual bad order-four row $P=a\otimes a$, so the orbit formula gives zero **on the row itself** whenever its square translation lies in $B$. On a bad short row $P=0$ and the first term is twice the character on the lift-square cycle, again zero. On the target $P=0$ and the first term is $2l(1)$. The [edge-weight check](local-test/nonsplit/scaling/orbit_weights.py) constructs invariant binary edge weights for the five common-image planes, starting from the explicit Heisenberg cocycle. Each is checked on all 46,080 positive directed Cayley edges. [Output](local-test/nonsplit/scaling/orbit-weights.txt)

In particular let $P_2$ be a full Sylow 2-subgroup of $Q$, take $B$ to be its common-image plane and choose $l(1)=1$. Restrict the finite universal class-two extension before imposing the bad relations to the preimage of $P_2$. Factor this preimage by the subgroup generated by all bad eighth powers there. This subgroup is normal, since bad images are conjugacy invariant, and is contained in the abelian group $D$. The character just constructed annihilates every one of these powers and takes value two on $x^8$. Thus the quotient is a finite extension of **the full Sylow subgroup of order 1,024** by a class-at-most-two kernel of exponent eight. In it the distinguished lift has order sixteen and all bad lifts have order at most eight. Its kernel retains exponent eight because it contains the square of the distinguished lift. The image group here is $P_2$; the [subsequent global certificate](local-test/nonsplit/scaling/fixed-parity/README.md) handles the mixed relations over all of $Q$.

The [polarization calculation](local-test/nonsplit/scaling/orbit-polar/README.md) shows why a direct transfer is difficult. The polar form recovers every orbit weight, while Sylow invariance of those weights would make the character vanish on the loop $x^2$. An eleven-word certificate excludes all linear combinations of the twenty complementary-line choices. A larger [coordinate certificate](local-test/nonsplit/scaling/orbit-polar/full-weights.json) excludes arbitrary modulo-four weights on the 14,400 edge orbits across the five common-image planes. Its sum differs from the target on an individual edge before grouping.

## Invariant quadratic corrections on graph edges

There is also an obstruction to replacing the local characters by a single quadratic correction with invariant coefficients. Use the directed $x$-edges and the two sets of coset spokes in the [graph for the relation group](local-test/nonsplit/scaling/orbit-polar/README.md). Consider any $\mathbf Z/4$-valued edge cochain $c$, and binary weights $m$ on unordered pairs of distinct edges, constant on $Q$-orbits. On the fourth-power cycle $A=[u^4]$ put $a=A\bmod 2$. The proposed test on $u^8$ is
$$
 c(A)+2\sum_{\{e,f\}}m(\{e,f\})a_ea_f \pmod 4 .
$$
It cannot kill every bad eighth power and detect $x^8$.

Indeed if $q$ is the image of $u$ and has order four, the chain of $u^4$ is the sum of the four $q$-translates of the chain of $u$. Thus its binary support is $q$-stable. On individual graph edges $\langle q\rangle$ acts freely, since an edge is specified by its group vertex and its type. No unordered pair of distinct edges is fixed by $q$: otherwise $q^2$ would fix each of its edges. All orbits on unordered pairs in the support therefore have even size. Summing the invariant weights gives zero modulo two. When $q$ has order dividing two, $u^4$ is the square of the loop $u^2$, hence $a=0$. This includes the target $u=x$.

Consequently only $c(A)$ remains on every tested word. To see the contradiction explicitly, take the quotient of the presentation group $F$ by $[R,R]R^8$ and all bad eighth powers, where $R$ is the free relation kernel. Before imposing the bad powers its kernel is the integral cycle lattice modulo eight. A bad eighth power represents $2[u^4]$ in this lattice. The map $2v\mapsto c(v)\bmod4$ is well defined on the doubled lattice. If it vanishes on all bad powers it vanishes on their normal closure, since all conjugates are again bad powers. A nonzero value on $x^8$ would then give a finite extension of $Q$ by an abelian kernel of exponent at most eight with a lift of order sixteen over the identity-matrix translation and every bad lift killed by eight. The [abelian-kernel obstruction](local-test/odd-transfer.md) excludes this. The argument concerns corrections with invariant coefficients on edge pairs; an invariant form defined only on the cycle space need not admit such a representation.

## Consequences for searches

A Sylow 2-subgroup of $Q$ projects onto transvections fixing one common column line. Every order-four square in it has image in that line. The same holds throughout the span of these squares, so its determinant space is zero. The argument also covers supports whose squares share a common kernel line. It constrains the determinant readout; the remaining alternating coordinates of an even relation need not vanish.

Together with the [four-square requirement](mixed-subgroup-obstruction.md), the subgroup generated by the order-four images of a detecting dependency must have order at least **96**. To check this, let it be $H$, with projection $P$ to $\mathrm{SL}_2(4)$. Its intersection with the translation group has dimension at least three because it contains four distinct nonzero squares. A 2-group gives zero determinant readout. For a non-2-group of order below 96, $|P|$ is an even non-power of two dividing 60 and less than 12. This leaves 6 and 10, in either case with a three-dimensional translation intersection. But an order-three element acts fixed-point-freely on $V$ with irreducible binary constituents of dimension two, and an order-five element with constituents of dimension four. Neither preserves a three-dimensional subspace. This excludes all smaller orders. The condition on the readout and square count can both hold at order 96: the binary subfield matrices with complement $\mathrm{SL}_2(2)$ supply all rank-one binary squares and span the identity matrix. This is a support example only.

The [four-square enumeration](local-test/nonsplit/scaling/square_spans.py) lists the 75 possible nonzero squares and tests all four-element subsets. The determinant span is computed from pair sums, since the determinant is quadratic and vanishes on each chosen matrix. Exactly 13,650 subsets give zero span, and 27,900 give each of the three possible lines. The remaining 1,118,100 give the full field. A dependency with exactly four square values can reach the target readout for at most 1,146,000 of the subsets. [Recorded counts](local-test/nonsplit/scaling/square-spans.txt)

Nazeeh Abdul-Hadi selected the problem and its verification requirements. OpenAI Codex developed the orbit-pair argument and the enumeration. Lean verifies the [parity identity and the weighted finite-family summation](lean/OrbitPairParity.lean). The determinant obstruction and the local extension are written proofs.
