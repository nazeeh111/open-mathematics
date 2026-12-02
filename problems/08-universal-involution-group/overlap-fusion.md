# Conjugation on the common subgroup

Let $L=\langle Y,c,a,d\rangle$ and $S=\langle v,a,c,b\rangle$ in the universal group $G_4$, with the [usual marked words](finite-amalgam.md). Write $I=\langle a,c,Y,v\rangle$. The marked overlap calculation gives an upper bound of 128 for $|I|$ and its image in the maximal finite quotient $M$ has order 128. Thus projection identifies this actual subgroup with the common subgroup of the finite factors $A,B$.

**The left subgroup adds no conjugations on the overlap.** For every $P\le I$ and every $t\in L$ with $P^t\le I$, there is $j\in I$ with $x^j=x^t$ for every $x\in P$. If $t^2=1$, one can choose $j^2=1$. Both statements concern the actual group $G_4$. The freedom to change the conjugator is essential.

## Proof for the left subgroup

The map $L\to A\le M$ is injective on $I$. An equality between images of two elements of $I$ is therefore an equality in $G_4$. It suffices to prove both assertions for $A$.

The [GAP verifier](overlap_fusion.g) checks that the 38 conjugacy classes of elements of $I$ lie in distinct classes of $A$. It takes representatives of all 782 conjugacy classes of subgroups of $I$. If two representative subgroups are conjugate in $A$, they have the same multiset of element classes of $I$. Only four pairs of different representatives have this property, and none is conjugate in $A$. For each subgroup representative $P$, the verifier also checks
$$
N_A(P)/C_A(P)=N_I(P)/C_I(P)
$$
as groups of automorphisms of $P$. The smaller image is contained in the larger. An upper bound for the latter's order is the product, over a generating list of $P$, of the numbers of possible images in $P$ from each generator's $I$-class. Where this bound does not settle equality, the script computes the normalizer and centralizer indices. These two checks prove the assertion for arbitrary conjugators. First match the target subgroup using $I$, then match the remaining automorphism.

For a square-one conjugator $t$, replace $P$ by $H=\langle P,P^t\rangle$. This subgroup is in $I$ and is normalized by $t$. Ordinary control gives an action on $H$ induced by $N_I(H)$, of order at most two. We need a square-one representative of that same action. Over the subgroup representatives, exactly 770 actions of order two have no such representative in $I$. For each, choose input elements one by one until no square-one element of $I$ gives the required images on all selected inputs. Simultaneous $I$-conjugation identifies equivalent lists. On this run there were 289 different lists, each involving at most two inputs. None admits a square-one conjugator in $A$.

For the last assertion take the elementary abelian layer $E$ selected by the verifier. For required input images $x_i\mapsto y_i$, enumerate all square-one elements of $A/E$ inducing the projected equalities. If $s$ is a representative and $X_i=x_i^s$, the corrected lift $se$ with $e\in E$ works exactly when
$$
e^s e=s^2,\qquad e^{X_i}e=X_i^{-1}y_i\quad\text{for every }i.
$$
These are simultaneous linear equations over $\mathbb F_2$. The verifier tests consistency in every candidate coset. Each failed list excludes its whole action. This also explains why dropping the order condition on the conjugator would give an insufficient check.

## The ordinary amalgam and the remaining gap

In the free product with amalgamation $A*_I B$, every conjugation between subgroups of $I$ agrees there with one induced by $B$. For a reduced word inducing such a map, the intermediate conjugates of the domain at syllable boundaries lie in $I$. Indeed, a first escape from $I$ leaves a nontrivial syllable in one factor, and the remaining alternating syllables give a reduced conjugate outside $I$. Replace each left syllable on its current subgroup by its representative in $I$.

For a square-one conjugator the representative in $B$ can again be chosen square-one. Use $H=\langle P,P^t\rangle$ as above. A nonidentity torsion element has a reduced expression $t=u h u^{-1}$ with $h$ a square-one element of a factor. This follows by cyclic reduction, since a cyclically reduced word of length at least two has powers of unbounded reduced length. Now $H^u\le I$ and $h$ normalizes it. Replace $u$ on $H$ by an element of $B$ as in the preceding paragraph. If $h\in A$, use square-one control to replace its action on $H^u$ as well. Conjugating the resulting central syllable back gives the desired square-one element of $B$.

For the selected $B$, precisely **200** ordered pairs of distinct involutions of $I$ are conjugate by a square-one element of $B$. Thus the same count holds in the ordinary free amalgam. It also holds in $B_0$, the image of $S$ in $M$. The two lists agree since $B\to B_0$ is injective on $I$ and the counts coincide.

Inside the actual subgroup $S$, the count is **exactly 200** by the [adjacent-centralizer descent](adjacent-centralizer-descent.md). The initial comparison below identifies the 38 witnesses requiring more relations. The upper bound comes from $S\to B_0$. For the lower bound let $F=\langle a,b,c\rangle$, the embedded rank-three group. The verified intersection of $F$ and $I$ in $B$ is precisely their common marked group $\langle a,c,Y\rangle$ of order 32. The corresponding relations hold in the genuine copies of $F$ and $I$: each restricts isomorphically on this group by projection to $M$. Start with the conjugations supplied inside $I$, add those witnessed in $F$ between elements of the common group, and conjugate each ordered pair simultaneously by elements of $I$. This gives 162 distinct pairs with witnesses in $S$.

The [upper-group check](overlap_fusion_upper.g) tests every remaining pair in the order-$2^{25}$ right upper group $R$ using the same affine lift equations. None of the 38 has a square-one conjugator in $R$. The sharper upper group of order $2^{18}$ has witnesses for all 38. Those witnesses descend to $S$.

There is an explicit comparison before imposing the remaining relations of $G_4$. Let $\widehat L$ and $R$ be the two finite [matched upper groups](first-obstruction-module.md#matching-the-two-finite-subgroups). Their maps to $G_4$ agree on $I$, so $U=\widehat L*_I R$ surjects onto $G_4$ and then onto $M$. The projection $\widehat L\to A$ is injective on $I$, giving the same square-one control as for $L$. Apply the reduced-word argument with right factor $R$. Exactly 162 ordered pairs admit a square-one conjugator **anywhere in $U$**. Each of the other 38 has one already in $B_0\le M$. Thus the two ends of the surjection chain give opposite answers on all 38 pairs. The centralizer descent proves that every one of these conjugations already occurs in the middle group. The full order remains undecided.

For the finite factors and the two-sided bound, run GAP from this directory. The second command also reconstructs $R$ and requires ANUPQ.

    gap -q -b -T -c 'Read("overlap_fusion.g"); ForceQuitGap(0);'
    gap -q -b -T -K 768m -c 'Read("overlap_fusion_upper.g"); ForceQuitGap(0);'

The conjugation calculations use GAP; the transfer arguments above are mathematical proofs. Lean coverage for entry 08 remains as documented in the [formalization inventory](lean/README.md).
