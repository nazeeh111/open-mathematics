# One commuting pair and the central involution of the marked triple

Let $U$ be the universal admissible group on square-one marks $a,b,c,d$ with $[a,b]=1$. Here admissibility means $(xy)^4=1$ on every square-one pair. Let $H=\langle a,b,c\rangle$, let $z=[[a,c],b]$, and let $N=\langle d^h:h\in H\rangle$. The group $H$ is the rank-three group with the one commuting pair, since killing $d$ is a retraction. This triple has order 64 by the [ordinary triple coset table](matching-finiteness.md). Taking $a=1+E_{12}$, $b=1+E_{34}$ and $c=1+E_{23}$ realizes the same triple in $\operatorname{UT}_4(2)$. These matrices generate the whole group, whose exponent divides four. Its center is $\langle z\rangle$ with $z=1+E_{14}$.

The maximal finite admissible marked image has order $2^{53}$ and class seven. It gives a noncommuting conjugate $[[d,z],d^{ca}]\ne1$, so the centrality reduction fails for the actual weight-three central involution $z$ of the marked triple. The ordinary finiteness question remains open.

## A single remaining test

Put $k=d d^z=[d,z]$. It has square one and commutes with $d$. The centrality question $k\in Z(N)$ is equivalent to the single equality

$$
[[d,[[a,c],b]],d^{ca}]=1
$$

in $U$. The equality has three parts to its reduction.

- For every square-one $h\in H$, the commutators $[d,z]$ and $[d,h]$ commute by the [commuting-pair row law](matching-finiteness.md), since $z,h$ commute. Thus $k$ commutes with $d^h=d[d,h]$.
- Every $h\in H$ of even $c$ parity lies in a dihedral subgroup of order eight containing $z$. In that subgroup, $z$ is its unique nontrivial central element and hence is the square of its rotation. The [exact rank-three model](lower.md), evaluated on two reflections and $d$, verifies that $k$ commutes with all eight $d^h$ in this local configuration. The triple in $U$ is an image of that universal rank-three group.
- The remaining 24 elements of $H$ have odd $c$ parity and order four. They are the orbit of $ca$ under inner conjugations of $H$, the swap of $a,b$, and the substitution $a\mapsto ab$ fixing $b,c$. Each lifts to an automorphism of $U$ fixing $d$. The inverse of conjugating the entire triple by a word of $H$ while fixing $d$ conjugates it by the inverse word. The swap and substitution are involutive and preserve the commuting relation. These automorphisms restrict to automorphisms of $H$ and fix its unique nontrivial central element $z$.

The [matrix verifier](one_edge_local.py) enumerates 42 dihedral subgroups of order eight, 18 containing $z$. Their union over those containing $z$ consists of exactly the 32 elements of even $c$ parity. It also enumerates 15 subgroups isomorphic to $C_2\times D_8$, all containing $z$, whose union is all of $H$. For odd $c$ parity, $z$ is independent of the local derived involution in every such cover. Hence a sufficient additional local identity is $[[d,z],d^{uv}]=1$ whenever $u,v$ are a dihedral reflection pair and $z$ is an independent central involution in $\langle u,v,z\rangle$. The odd-parity order-four elements are rotations in the dihedral factor of a suitable cover with this $z$ as its independent generator. The results for the marked orbit use only the single test above.

The [exact adjacent-pattern model](matching-adjacent.md) gives a counterexample to the sufficient local identity with an independent central mark. Take $u=b$, $v=c$ and $z=a$, with $a$ commuting with $b,c$. Its admissible group of order $2^{18}$ has $[[d,a],d^{bc}]\ne1$. This does not test the marked $\operatorname{UT}_4(2)$ configuration above, where $z=[[a,c],b]$ has the additional weight-three expression.

## Finite-model check and conditional reduction

The [matching-model check](one_edge_matching.g) finds no noncommuting conjugator among all 64 marked $h$ in the admissible order-$2^{18}$ group with $[a,b]=[c,d]=1$. It also tests all 126 independent central involutions in the centralizer of the fixed reflection pair $u=a,v=c$ against the 6,528 square-one candidates $d$ that commute with neither reflection. It finds no obstruction there. If a candidate commutes with one reflection, conjugation by $uv$ either reduces to a single reflection or is conjugate by $v$ to conjugation by $u$. The scan is evidence in this specified finite group and fixed reflection pair.

If the single test holds in $U$, the $H$-conjugates of $k$ are central in $N$ and square-one. They generate a finite elementary abelian subgroup of order at most $2^{64}$, normal in $U$, since $U=NH$. Killing it forces $d$ to commute with $z$. Then $z$ is central in the resulting quotient and can be killed by a further kernel of order at most two. This reduces the finiteness question for $U$ to that quotient, where the image of $H$ has order 32 and class two. Indeed the retraction to $H$ kills the conjugates of $k$ and descends to a retraction onto $H/\langle z\rangle$ after killing $z$. The reduction itself does not require admissibility to descend to that quotient.

Run the checks from this directory.

    python3 one_edge_local.py --rank-three
    gap -q -b -T -K 512m -c 'Read("one_edge_matching.g"); ForceQuitGap(0);'

## Genuine-relator finite upper cover

The [upper-cover check](one_edge_upper.g) starts with the certified rank-four finite-image cover of order $2^{268}$. Imposing $[a,b]=1$ gives a finite cover of order $2^{111}$ and class nine. The extra witnesses are $ab$, $z$ and $d d^z$, all square-one in $U$, together with the original marks. The script closes the witness set in rounds under conjugation by a mark and under taking the square of a product of two witnesses. Each imposed square and fourth-power law holds in $U$. Three rounds give cover orders $2^{85},2^{55},2^{55}$, with final class seven. The marked test remains nonidentity in each cover. The covers can have additional square-one elements and can fail the pair law. Their nonzero value therefore does not give a counterexample in an admissible group.

With the GAP and ANUPQ setup used by [the existing upper cover](finite-images.md), run:

    gap -q -b -T -K 768m -c 'Read("one_edge_upper.g"); ForceQuitGap(0);'

The [full marked-triple witness check](one_edge_h_witnesses.g) starts from the 28 square-one elements of $H$, including identity, and all 64 conjugates of $d$ by $H$. It adds their squared pair products, yielding 1,123 square-one witnesses. Among their checked pair laws, exactly one distinct nonidentity relator survives in the order-$2^{55}$ cover. Killing it gives order $2^{54}$ and class seven. The marked test still survives in this upper cover.

    gap -q -b -T -K 1024m -c 'Read("one_edge_h_witnesses.g"); ForceQuitGap(0);'

## Exact maximal finite admissible image and obstruction to the marked test

The [affine descent](one_edge_descent.g) starts with the order-$2^{54}$ cover. It finds one nonidentity fourth-power defect and the quotient by its normal closure has order $2^{53}$. The second scan finds no defects, proving that this quotient itself is admissible. In both scans there are 301 liftable fibres over the quotient by the fourth lower-central term and 45,451 unordered pairs of liftable fibres, including the same-fibre case. The final lower-central factor dimensions are $4,5,6,10,10,12,6$. The marked test $[[d,[[a,c],b]],d^{ca}]$ is nonidentity in this admissible model. Thus $[d,z]\notin Z(N)$ in the universal one-edge group, and the central reduction described above cannot be used there.

For the scan, let $V=\gamma_4(Q)$ in the current cover $Q$. The script checks that $V$ is elementary abelian. For each square-one coset in $Q/V$, choose a representative $x$. The square of $x t$ for $t\in V$ equals $x^2 t^x t$. Solving $t^x t=x^{-2}$ over $\mathbb F_2$ determines whether the fibre contains square-one elements. A particular solution gives a square-one representative $u$, and the kernel gives all differences between lifts of $u$. For two fibres with square-one representatives $u,v$, put $r=uv$. The product of lifts $u t$ and $v s$ is $r(t^v s)$. Its fourth power is $r^4$ multiplied by the linear norm
$$
\mathcal N_r(t^v s)=(t^v s)(t^v s)^r(t^v s)^{r^2}(t^v s)^{r^3}.
$$
The scan checks $r^4$ and the norm on each direction in both fibre kernels, conjugating the first kernel by $v$. These checks certify the pair law over all lifts, and their values generate the same normal subgroup as the fourth powers of all tested pair products. In particular a norm direction is the difference of the fourth-power values for two actual pairs.

Every finite image of $U$ is an image of the starting rank-four finite cover. The one-edge relator and genuine-word witness relators vanish in every such image, so its order divides $2^{54}$. At each affine descent stage an actual square-one pair in the current cover maps to a square-one pair in any admissible image, where its fourth power vanishes. The order-$2^{53}$ model therefore maps onto every finite admissible marked image of $U$. It is itself such an image and has class seven, proving that it is the exact maximal finite admissible image. Other finite quotients may acquire new involutions, so their pair laws require a separate check. The largest finite image of $U$ has order either $2^{53}$ or $2^{54}$ and class seven, and its kernel is $\gamma_8(U)$ by the stabilization at $\gamma_{11}$ inherited from the rank-four group. If $U$ is finite, then $U$ is itself admissible and has order $2^{53}$. Ordinary finiteness remains open.

    gap -q -b -T -K 1024m -c 'Read("one_edge_descent.g"); ForceQuitGap(0);'
