# Order-128 Sylow kernels for the three-column crown

Let the quotient be the matrix crown Mat₃(𝔽₂) ⋊ GL₃(𝔽₂), of order 86,016. Assume every maximal-order 2-element projects to an invertible translation. The [earlier reduction and order-64 exclusion](../kernel-outer.md#the-rank-three-crown) give a Sylow kernel of order at least 128. This package excludes order 128. The order of the extension is therefore divisible by **22,020,096**. The argument permits odd factors in the full kernel.

Use the Sylow normalizer from the earlier reduction. Write $B$ for its normal Sylow subgroup over the base, $K$ for the Sylow kernel, $e$ for the exponent of $K$, and $x$ for a maximal lift in $B$. Then $x$ has order $2e$, while all 2-elements projecting to singular translations have order at most $e$. Write $S$ for GL₃(𝔽₂), $U$ for its binary natural module, and $V=U^3$ for the base.

## Catalog scan

The [scan](scan.g) considers all 2,328 order-128 identifiers. It discards an abelian kernel and a kernel whose elements of order at most $e/2$ form a subgroup, by the earlier quadratic obstruction. The minimum Frattini rank is three, since the automorphism order must be divisible by seven and the kernel of the Frattini action is a 2-group.

The scan also discards kernels whose center has binary 2-torsion of rank two, or rank three with proper nonzero intersection with the derived group. In rank two the automorphism group of this torsion space is soluble and prime to seven. In rank three the characteristic proper subspace forces the action into a soluble parabolic of order 24, again prime to seven. In either case $B$ acts trivially: its action factors through $V$, on each nonzero quotient of which the normalizer induces the faithful action of $S$. The terminal derived subgroup $D$ of the normalizer also acts trivially since the target automorphism group is soluble. The group $BD$ still maps onto the perfect crown and contains $x$. Choose a central line fixed by $BD$ and missing $x^e$. Quotienting by it keeps the maximal lift and rank condition, and gives a Sylow kernel of order 64, which was already excluded.

For all other groups the scan requires the nonsolvable outer group order to be divisible by $2^6|S|=10{,}752$, since at least two natural base copies survive in the outer action. It requires $2^9|S|=86{,}016$ if the center has exponent less than $e$, by the removed-column argument. It also uses the full divisor for a cyclic center. In that case the base acts trivially on the center, whose automorphism group is a 2-group. If a column were inner, write $x=cy$ with $c$ over that column centralizing $K$ and $y$ over a singular matrix with that column removed. Their commutator belongs to the center, is fixed by $B$, and has order at most two because $y^2$ commutes with $c$. The class-two power formula would give $x^e=1$, since $e$ is divisible by four and both $c,y$ have order at most $e$.

These tests leave six identifiers. [Recorded scan](scan.txt)

## Four exclusions from order-seven characteristic factors

Let $X$ be the acting outer image, and let $P$ be the terminal derived subgroup of the full outer automorphism group. The terminal derived subgroup of $X$ maps onto the simple group $S$ through its action on the outer base image. It contains that base image because commutators with each derived subgroup of $X$ still generate the base image. Consequently it lies in $P$ and still maps onto $S$ after intersecting with the largest normal 2-subgroup $R$ of $P$ and factoring out that intersection. A normal 2-subgroup maps trivially into the simple group $S$.

For the four identifiers below, the [module replay](modules.g) gives $|P/R|=168=|S|$. Thus the outer base image lies in $R$. It has three copies of one natural module because these four cases all require full outer base image.

An order-seven element inducing an order-seven element in $S$ can be chosen from the terminal derived subgroup of $X$. The recorded Sylow seven subgroup of $P$ has order seven, so all such cyclic subgroups are conjugate. On $U$ a generator has one irreducible binary cubic factor. On $U^3$ it must have the same cubic three times. The two possible cubics are $t^3+t+1$ and $t^3+t^2+1$. Intersect the outer base image with the iterated Frattini subgroups of $R$. Each resulting layer embeds in the corresponding Frattini layer of $R$, so the multiplicity of either cubic is at most its total multiplicity across those layers.

| SmallGrp identifier | Order of $R$ | Multiplicities of the two cubics |
| --- | ---: | --- |
| 1599 | 2,048 | 1 and 2 |
| 2306 | 1,024 | 2 and 1 |
| 2307 | 1,024 | 2 and 1 |
| 2308 | 1,024 | 2 and 1 |

Neither multiplicity reaches three. The replay also records a bound for 2320 and 2322, which require the separate argument below. [Recorded characteristics](modules.txt)

## The two elementary central quotients

For identifier 2320 take $C=Z(K)$. Both $C$ and $K/C$ are elementary abelian, and $K/C$ has rank two. For identifier 2322 take $C$ to be the subgroup of elements of order dividing two in $Z(K)$. Its quotient $K/C$ is elementary abelian of rank three and has the characteristic line $Z(K)/C$. These properties are computed by the [metadata replay](metadata.g). In both cases $C$ is characteristic and elementary abelian.

The action on $K/C$ has soluble image of order prime to seven. In the first case it is contained in GL₂(𝔽₂), and in the second case it preserves the indicated line in GL₃(𝔽₂). Inner automorphisms of $K$ act trivially on this section, so $B$ acts trivially by the same base-image argument as in the catalog scan. The terminal derived subgroup acts trivially by solubility. Passing to $BD$ preserves the full quotient and $x$.

The kernel $K/C$ is therefore elementary abelian and central in $B/C$. Squaring defines a well-defined quadratic function from $V$ to $K/C$, invariant under $S$ because $BD$ acts trivially on its target. Every such function is zero. The natural module $U$ is irreducible, and $U$ and its dual are inequivalent since the two distinct irreducible order-seven cubics are reciprocal. Thus $V=U^3$ has no nonzero invariant linear functional or bilinear form. Applying each linear functional on the target, polarization of the quadratic function gives an invariant bilinear form and hence zero. The resulting additive function is invariant and also zero. It follows that $x^2$ lies in $C$, of exponent two, contradicting $|x|=2e>4$.

This excludes both remaining groups. [Recorded metadata](metadata.txt)

## Replay

Use GAP 4.15.1 with SmallGrp.

```sh
for check in scan modules metadata
do
    gap -q -b --quitonbreak "$check.g" | sed 's/[[:blank:]]*$//' | diff -u "$check.txt" -
done
```
