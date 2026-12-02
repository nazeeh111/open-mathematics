# The binary module of marked conjugates

The [centralizer descent](adjacent-centralizer-descent.md) sharpens the upper bound for the genuine right subgroup from $2^{25}$ to $2^{18}$. In the smaller upper group $q$ has module rank three, so its actual rank is two or three.

Let $F=\langle a,b,c\rangle$ and $q=[a,b,c,d,a,d,c]$. The subgroup $V=\langle q^F\rangle$ of ordinary $G_4$ is elementary abelian. Its rank is between two and five after the substitution test below. Rank at least four would force the [first equation](first-obstruction.md) to fail and certify infinitude. Rank at least three already distinguishes $G_4$ from its maximal finite image.

Indeed $q$ commutes with $c$ by the involution law, and with $a$ by the [class-two triple calculation](class-two-triple.md). The subgroup $\langle q,a,c,b\rangle$ is therefore an image of the exact finite [adjacent-pair group](matching-adjacent.md) of order $2^{18}$. In that group, with marks $Q,A,C,B$, the normal closure $E$ of $Q$ is elementary abelian of rank seven. Its complement $\langle A,C,B\rangle$ is the full rank-three group of order $2^{11}$. These assertions follow from the verifier below, or for the trivial intersection by deletion of $Q$. Thus $V$ is an actual quotient of $E$ as a binary $F$-module. Its image in the exact maximal finite image $M$ has rank two.

The rank is exactly two if and only if both $[[q,b],a]$ and $[[q,b],c]$ vanish in $G_4$. In fact $q$ is fixed by $a,c$, and $[q,b]$ is fixed by $b$. If the two equations hold, the span of $q$ and $[q,b]$ is stable under all of $F$ and generates $V$. Conversely, the action on a binary two-dimensional space has 2-subgroups of order at most two; $a,c$ fix $q$ and $b$ moves it, so $a,c$ act trivially there. Three distinct conjugates of $q$ under $F$ would already certify infinitude.

The kernel $K$ of the marked map from the adjacent-pair group to $\langle q,a,c,b\rangle$ in $M$ has rank five and is contained in $E$. The kernel of the map to $\langle q,a,c,b\rangle$ in the full group must therefore be an $F$-invariant subspace of $K$. The verifier enumerates all such subspaces and tests membership of $[[Q,B],C]$.

| Rank of the quotient of $E$ | Candidate kernels killing the first defect | Candidate kernels preserving it |
| ---: | ---: | ---: |
| 2 | 1 | 0 |
| 3 | 1 | 2 |
| 4 | 1 | 4 |
| 5 | 0 | 3 |
| 6 | 0 | 3 |
| 7 | 0 | 1 |

These 16 subspaces are upper-bound candidates. The marked subgroup in $G_4$ realizes one of them. The enumeration does not settle which one. If $G_4$ is finite, only the rank-two case is possible.

Run the [verifier](first_obstruction_module.g) with GAP and ANUPQ. It also exports the seven binary coordinates for every left-normed tail of $q$ on $a,b,c$ through four more letters. All longer tails vanish because the adjacent-pair group has class five.

    gap -q -b -T -K 768m -c 'Read("first_obstruction_module.g"); ForceQuitGap(0);'

There is also an ordinary finite subgroup containing $F$ and $v=[a,b,c,d,a,d]$. Put $Y=[a,b,c]$ and $u=[Y,d]$. The triple $u,a,d$ has a commuting pair $u,d$, so its class is at most three and $v=[u,a,d]$ is central there. In particular $[v,a]=1$. Also $[[v,c],a]=[q,a]=1$, and the cyclic triple identity gives $[[a,c],v]=1$. Hence $v,a,c$ form a class-two triple with a commuting pair. The exact class-two triple bound gives $|\langle v,a,c,b\rangle|\le 2^{33}$ in the original group. Its image in $M$ has order $2^{16}$. Inside the *generic* class-two triple model on this marking the subgroup on $[v,c],a,c,b$ has the full adjacent-pair order $2^{18}$, so this particular enclosure alone allows all seven module directions.

## Restrictions from endomorphisms of the ordinary group

The sixteen candidate kernels reduce to eight by substituting genuine words in the original marks. The remaining counts by rank are $(1,0),(1,2),(0,3),(0,1)$ for ranks two through five, with each pair listing kernels killing and preserving the first defect, respectively. Every surviving kernel contains the coordinates of $[q,b,a,c]$ and $[q,b,c,a,b]$. Thus both words vanish in $G_4$. These implications concern the ordinary group because the kernel for its actual module must survive all substitutions.

Here is the argument for that restriction. Put $Y=[a,b,c]$ and $H=\langle Y,c,a\rangle\le F$. In the exact rank-three group $H$ has order 32. It is also the marked triple in the exact local model on $Y,c,a,d$, where it has the same order. The natural identification therefore respects the breadth-first enumeration by $Y,c,a$ in both groups.

Choose square-one replacements $a',c'\in H$, $b'\in F$ with $Y'=[a',b',c']\in H$, and a square-one $d'$ in the local model on $Y,c,a,d$. Via the map from that local model to the true subgroup, these four elements specify an endomorphism of $G_4$. The [GAP calculation](first_obstruction_substitutions.g) tests whether $q'=[Y',d',a',d',c']$ is a product of conjugates $q^h$, $h\in H$, in that model. Every matching product gives the corresponding equality in the full group. There are 104 possible nonidentity triples $(Y',a',c')$ in the [fixture](first_obstruction_triples.g), independently enumerated by the [Python verifier](first_obstruction_substitutions.py). Cases with identity input give $q'=1$. For $d'$ the calculation includes the original mark and one square-one lift per liftable fibre modulo the fourth lower central term. Replacing such a lift by another in its fibre cannot change this weight-five commutator in a group of class six. The computation uses only successful local identifications.

Each match sends $V$ into itself. Write $J$ for a candidate kernel in $E$. Express the images of seven independent bracket tails using the product for $q'$ and the actions of $a',b',c'$. This defines a binary linear map $S$ on the chosen coordinate space. For the actual kernel it must send $J$ into $J$. Moreover $S([e,g])$ must equal $[S(e),g']$ modulo $J$ on each basis vector $e$ and each marking letter $g$ of $F$. These checks use the linear difference $[e,g]=e+e^g$ in the elementary abelian module. They need not hold as exact equalities in the initial seven-dimensional upper model. Applying all 32 nonzero substitution action patterns gives the eight candidates above; the rank-two kernel from $M$ survives independently as a positive control.

Run the three commands from the problem directory to verify the kernel enumeration and the two forced zero words.

    gap -q -b -T -K 768m -c 'Read("first_obstruction_module.g"); ForceQuitGap(0);' > /tmp/g4-module.out
    gap -q -b -T -K 768m -c 'Read("first_obstruction_substitutions.g"); ForceQuitGap(0);' > /tmp/g4-substitutions.out
    python3 first_obstruction_substitutions.py /tmp/g4-module.out /tmp/g4-substitutions.out

The two vanishing tails also have a shorter verification. The local orbit calculation gives $q^h=q$ for every $h\in H$. In the seven-dimensional module, $[q,Y]$ has the same vector as $[q,b,a,c]$. Its bracket with $b$ has the same vector as $[q,b,c,a,b]$. The Python verifier checks both vector identities. This directly forces the two relations in the original group.

## Matching the two finite subgroups

The order of $\langle v,F\rangle$ is between $2^{16}$ and $2^{25}$. For the improved ordinary upper bound, take two copies $L,R$ of the exact class-two triple model, on the markings $(Y,c,a,d)$ and $(v,a,c,b)$. In each copy form the ordered tuple $(a,c,Y,v)$ by evaluating the missing word, $v=[Y,d,a,d]$ on the left and $Y=[a,b,c]$ on the right. Both homomorphisms to $G_4$ agree on this tuple.

Let $P\le L\times R$ be generated by the four paired tuple entries. Whenever $(1,r)\in P$, the word producing that pair evaluates to the identity in $G_4$, so $r$ may be killed in the right upper group. The symmetric rule applies to $(l,1)$. The two marked subgroups initially have orders 128 and 1,024, with diagonal subgroup of order 1,024. The order-eight kernel in the right factor reduces its upper group from order $2^{33}$ to $2^{26}$ after normal closure. In this quotient the elementary-layer involution-pair scan finds one nonidentity defect, reducing the right group to order $2^{25}$. Every such defect vanishes in the actual image, since images of square-one elements are square-one. The next scan checks all 67,896 pairs of liftable fibres and finds no further defect. The common subgroup now has order 128 on both sides and the paired subgroup projects isomorphically onto both. The right upper model has $q$-module rank five. The genuine subgroup in $M$ provides the lower bound. The two matched upper groups still allow the first defect to survive.

    gap -q -b -T -K 768m -c 'Read("first_obstruction_overlap.g"); ForceQuitGap(0);' > /tmp/g4-overlap.out
    python3 first_obstruction_substitutions.py /tmp/g4-module.out /tmp/g4-substitutions.out --overlap /tmp/g4-overlap.out

## Conditional local models

Imposing each candidate kernel on the order-$2^{25}$ right upper group and then checking every square-one pair leaves all eight candidates. Thus each listed module actually occurs in a finite admissible local group when $v$ is a marking. Realizing $v=[a,b,c,d,a,d]$ in the same admissible group as the original four marks is an additional requirement.

Write $A=[q,b,a]$, $B=[q,b,c]$, $C=[q,b,c,a]$. The three commute. The rows list relations imposed in addition to the unconditional module identities.

| Additional words set to one | Local group order | Rank of the $q$-module | Size of $q^F$ |
| --- | ---: | ---: | ---: |
| $A,B,C$ | $2^{21}$ | 2 | 2 |
| $A,C$ | $2^{22}$ | 3 | 4 |
| $B,C$ | $2^{23}$ | 3 | 4 |
| $AB,C$ | $2^{22}$ | 3 | 4 |
| $A$ | $2^{23}$ | 4 | 8 |
| $C$ | $2^{24}$ | 4 | 8 |
| $AC$ | $2^{23}$ | 4 | 8 |
| none | $2^{25}$ | 5 | 16 |

The [GAP verifier](conditional_module_quotients.g) imposes the displayed ordinary normal relations, checks the pair law on the quotient and recomputes the module rank. In every row the first quotient is already admissible. Separately the [binary action verifier](first_obstruction_substitutions.py) computes the orbit under the three marks in each surviving module. If $V$ has rank $r$ in the full group then $|q^F|=2^{r-1}$. In fact the orbit under the dihedral subgroup $\langle a^b,c^b\rangle$ is precisely the fibre $q(V\cap D)$, where $D$ is the finite residual. The check enumerates this orbit and compares its vectors with the kernel coset of the marked projection to $M$.

    gap -q -b -T -K 768m -c 'Read("conditional_module_quotients.g"); ForceQuitGap(0);'
