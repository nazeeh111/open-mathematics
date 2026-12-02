# Complete spacing classification for reflected mixed four-tap filters at five

**Theorem.** With one sign and one twice-sign interior coefficient over the field of five, every reflected four-tap filter admitting a nonempty binary word has one of four reduced spacing ratios. Each such filter admitting a binary Golay pair forces descent to a binary Golay pair of one tenth the length.

Work over the field of five and let $\lambda=2\sigma$, where $\sigma=\pm1$. Normalize the binary filter equation $A W^*=\lambda BW$ to $W(0)=1$, with both words starting at the same sign. Suppose $W$ has taps at $0,r,s,r+s$ with distinct positive $r,s$ and that one interior coefficient is a sign and the other is twice a sign. Interchange the names of $r,s$ to put the sign $\epsilon$ at $r$. Write $x=z^r$, $y=z^s$. The endpoint condition gives $W=1+\epsilon x+by+\lambda xy$.

If $\epsilon b=\lambda$, then $W=(1+\epsilon x)(1+by)$. The first factor is its reciprocal up to a sign, so cancellation gives a binomial filter. Such a filter has no positive binary word. [Binomial proof](low-degree.md)

In the remaining case $b=-\epsilon\lambda$, set $U=(A+B)/2$, $V=(A-B)/2$ and $T=\epsilon xU$. The exact modular equation becomes
$$\lambda(V-T)+\epsilon y(V+T)=0.$$
Indeed $W=(1+\epsilon x)-\epsilon\lambda y(1-\epsilon x)$, and expanding the residual gives twice the left side. The nonzero entries of $U,V$ are signs and exactly one occurs at every position of the binary word.

Along each residue class modulo $s$, write $C_j=V_j-T_j$ and $D_j=V_j+T_j$. Both belong to $\{0,\pm1,\pm2\}$ and $\lambda C_j=-\epsilon D_{j-s}$ modulo five. Starting with $D_{j-s}=0$ allows an empty site or two equal signs. In the latter case write their common value $a$, so $D_j=2a$. The next site has $C=-\epsilon\sigma a$ and exactly one sign. Its $D$ is either $C$ or $-C$, depending on which row carries that sign. At the following site $C$ has magnitude two, hence the two signs are opposite and $D=0$. This restores the initial state. Consequently the two rows $(V,T)$ are a disjoint union of translated signed triples. With variable $y=z^s$ and $e=\epsilon\sigma$, the two possible columns are
$$
u=(1-ey-y^2,\,1+y^2)^t,\qquad v=(1+y^2,\,1+ey-y^2)^t.
$$
Thus $(V,T)^t=uE+vF$ for disjoint ternary polynomials $E,F$ carrying the signed starts of the triples. For Laurent conjugation $y\mapsto y^{-1}$, direct multiplication gives $u^\dagger u=v^\dagger v=5$ and $u^\dagger v=0$. It follows that the original binary pair is Golay precisely when $EE^\dagger+FF^\dagger=n/5$, where $n$ is its length. This produces a complementary pair with one fifth of the total number of signs. The signed starts can have gaps.

The occupied sites in $U=\epsilon x^{-1}T$ and $V$ from a triple starting at $j$ must tile the original word interval. Relative to $j-r$, their four common offsets are $0,r,2s,r+2s$, and the middle site is at $r+s$ for column $u$, or $s$ for column $v$. Repeated offsets within a tile violate disjointness and rule out that tile. Conversely, given an interval tiling by these two marked shapes, its types and signs reconstruct $U,V$ by these formulas. Distinct tiles cannot overlap in either row, since they cover disjoint sites in the original word. At a shared shifted site, a $V$ sign and a $T$ sign from different triples could occur; the linear modular equation nevertheless holds by superposition. The restored binary rows $U+V,U-V$ satisfy the filter. The displayed Gram identity then decides their complementarity.

## A finite symbolic prefix covering all positive spacings

Repeat any positive interval tiling by translations of its length to tile the nonnegative half-line. Fix $m=4$ and require coverage only at the nonnegative integers among $ir+js$ for $-m\le i,j\le m$. Every tile covering such a target $t$ starts at $t-u\ge0$ for some offset $u$ from its shape. Its five sites are $t-u+v$ for offsets $v$ from the same shape. Reject a tile having coincident sites. Choose disjoint placements that cover all the required targets. Failure suffices to exclude the underlying ratio.

All these site coordinates have coefficient pairs in $[-m-1,m+1]\times[-m-2,m+2]$ as linear forms in $(r,s)$. This box also includes zero, all targets and candidate starts. The signs and order of all the coordinates are constant between consecutive critical slopes. If any two distinct such forms coincide at positive $r/s$, then $r/s=b/a$ for $1\le a\le 2m+2$ and $1\le b\le 2m+4$. There are 76 distinct fractions in this rectangle at $m=4$. Test every fraction itself and one positive rational in each of the 77 open intervals they determine, including the unbounded interval. Coordinates that agree identically do so in every cell. Inside any open interval the order-preserving correspondence between the site coordinates identifies the two exact-cover instances completely.

The [symbolic prefix verifier](reflected_tiling.py) checks all 153 instances with two finite searches. The first branches on a target with few available placements and intersects integer masks. The second always chooses the earliest uncovered target and constructs the legal covering tiles from their offsets using sets. Either branch adds a disjoint tile covering a new target, so both searches terminate. Only the four isolated point slopes $1/3,2/3,3,4$ pass. At the other 149 instances the relaxed prefix itself has no tiling. The full tilings and all accepted block lengths at the four point slopes are checked below.

~~~sh
python3 reflected_tiling.py
~~~

For a common divisor $k$ of the delays, the tiles split into residue classes modulo $k$. Some nonempty class tiles a finite interval with spacings divided by $k$. This gives an exact test for each reduced ratio without a length cutoff. Starting with zero occupancy, scan positions left to right. At an occupied current position shift the mask by one. At an empty position place either tile starting there if all of its sites are free, then shift. Reaching zero again gives a positive tiling. The mask width is at most $r+2s+1$, so testing all reachable states also proves nonexistence when there is no return.

For the 322 ordered coprime spacing pairs of total degree at most 32, the only reduced pairs admitting a tiling are $(1,3),(2,3),(3,1),(4,1)$. Each has shortest tiling length ten. Run the exact standard-library check with the indicated bound. [Verifier](reflected_five.py)

~~~sh
python3 reflected_five.py --max-degree 32
~~~

The first-return tiling in each of the four admitted ratios is unique. The check explores every branch from the zero mask until it either dies or returns to zero, stopping the branch at its first return. It asserts that the frontier is empty, so the length-ten returns exhaust every possible block. Number the tile with middle offset $r+s$ by 0, and the one with middle offset $s$ by 1. The following are all the starts within a width-ten block, recorded as (position, type).

| $(r,s)$ | First start | Second start |
| --- | --- | --- |
| $(1,3)$ | $(0,0)$ | $(2,1)$ |
| $(2,3)$ | $(0,0)$ | $(1,1)$ |
| $(3,1)$ | $(0,1)$ | $(4,0)$ |
| $(4,1)$ | $(0,1)$ | $(3,0)$ |

Hence for any undilated admitted ratio, a word has length $10m$. Within each ten positions there is one independent sign of each type, at fixed offsets. The signed starts have the form $E=z^a E_0(z^{10}), F=z^b F_0(z^{10})$ where $E_0,F_0$ are full binary rows of length $m$ and the offsets include the common shift $r$ from tile starts to triple starts. The Gram identity gives a Golay word exactly when $E_0,F_0$ are Golay. Arbitrary signs in the first tile may require a common negation to normalize the initial letter.

For a common dilation $k$ of the two spacings, the residue channels have lengths differing by at most one. Every nonempty length must be a multiple of ten, so all $k$ are nonempty and have the same length $10m$. Removing the monomial shifts $z^{ka},z^{kb}$ from $E,F$ gives signed starts at all positions $i+10kj$, $0\le i<k$ and $0\le j<m$. A lag is $(i'-i)+10k(j'-j)$; since $|i'-i|<k$, distinct displacement pairs give distinct lags. Thus constant combined norm for the starts implies vanishing of every nonzero two-dimensional correlation of the two filled $k$-by-$m$ sign arrays. Ordering the entries as $i+kj$ sums these correlations by lag and gives a binary Golay pair of length $km=n/10$. In particular no smallest outside-family pair can arise from any reflected mixed four-tap filter at five, at any spacing or dilation.
