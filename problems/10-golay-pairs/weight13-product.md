# Descent by 26 for products from seven weight-13 ternary seeds

**Theorem.** Start with one of the seven weight-13 ternary complementary pairs in Table 3 of Craigen, Georgiou, Gibson and Koukouvinos. Permit a common positive integral dilation, independent row reversals and sign changes, interchange, and any relative translation that makes the two supports disjoint. Write $u,v$ for the sum and difference of the resulting rows. If the ordinary product
$$ X=ue-v^\dagger f,\qquad Y=ve+u^\dagger f $$
with a ternary complementary pair $e,f$ gives two binary rows on a common interval of length $n$, then $26\mid n$ and a binary aperiodic Golay pair exists at $n/26$. Thus this entire construction cannot produce a *least* outside-family length. At length 338 it would require a binary Golay pair of odd length 13. The unrestricted question at 338 stays open. The seven seeds are explicit inputs, without any assumption of catalogue completeness. [Source table, p. 957](https://doi.org/10.1016/j.jcta.2005.07.013) · [Ternary product and norm identity](ternary-product.md)

### The tiling forced by binary output

Normalize the earlier row to start at zero, using interchange if necessary. Let $A,B$ be the two oriented base supports with minimum zero and common maximum $L$. Both endpoint letters are nonzero in every displayed seed. The support of $u,v$ is $T=gA\cup(s+gB)$, disjoint by hypothesis, with dilation $g>0$ and displacement $s>0$. Its maximum is $d=Lg+s$. The dagger means Laurent reversal $z\mapsto z^{-1}$. A row of the product is tiled by $T$ and its reflected shape $d-T$. Indeed the total number of raw signed terms across both outputs is the product of the two input weights; norm multiplicativity gives that same total as the number $2n$ of nonzero output coefficients. Hence every occupied position has a unique contribution. If $X_0,Y_0$ are the start sets for the two tile orientations in the normalized interval $[0,n)$, they are translates of the outer row supports. Translating a row preserves ordinary autocorrelations.

Periodically repeat this exact tiling with period $n$ and write $x(k),y(k)$ for the binary start indicators. Put $A'=L-A$, $B'=L-B$. With the natural convolution convention, define
$$
H(k)=\sum_{j\in A}x(k-jg)+\sum_{j\in B'}y(k-jg),\qquad
G(k)=\sum_{j\in B}x(k-jg)+\sum_{j\in A'}y(k-jg).
$$
Both take values zero or one and $H(k+s)=1-G(k)$ for every integer $k$. Neither orientation can start in the last $Lg+s$ positions of the original interval.

### The finite graph

Along a residue channel $k+ig$ record a start of the first kind as 1, the other as 2, and no start as 0. They cannot both start at a single site. The base graph stores all nonzero starts in the last $L$ positions and their kinds. For a new letter, compute $H,G$, discard either sum above one and advance the window. Label each edge by $(H,1-G)$ and by its start letter. Generating states from an empty history covers all possible periodic histories: any length-$L$ suffix of a genuine history can be read from zero, since dropping earlier occupied terms can only decrease the two sums.

A pair of adjacent channels at $k,k+s$ gives a directed closed walk in the paired graph, matching the second label of the first edge to the first label of the second. Keep only edges of that graph on directed cycles (their ends belong to the same strongly connected component), and only base edges projected by surviving paired edges as **both** a first and a second channel. Repeat to stability. Every actual edge survives because the source is periodic and it has both neighbors at shifts $\pm s$. The same matching of a surviving pair with one more channel, followed by the cycle test, checks all triples of consecutive channels.

The [checker](weight13_product.py) runs this calculation for all 56 orientations and first checks every signed source autocorrelation. Six seeds have no surviving triple-channel cycle. Only the original length-11 seed survives. For each of its eight orientations the triple-channel graph consists of two directed simple cycles of length 26. In each channel of a cycle, each kind of start occurs exactly once. If their phases modulo 26 are $x_i,y_i$ for channel $i$, the difference $y_i-x_i$ is constant across the triple and distinguishes its type; $x_{i+1}-x_i=\delta$ is fixed by this type. For the unaltered input the two tuples $(y_i-x_i,\delta)$ are $(12,3)$ and $(23,14)$. The [receipt](certificates/weight13-product.json) gives every orientation. The overlaps between consecutive triples preserve the phase difference within the shared channel, so the same $\delta$ propagates along the entire $s$-orbit.

### Recovering the outer length

Write $h=\gcd(g,s)$. Modulo $26g$, each residue modulo $g$ contains exactly one start of the first kind. Fix a residue modulo $h$. Its $g/h$ starts are permuted by translation by $s+\delta g$: the next channel's unique phase advances by $\delta$. The permutation is transitive because adding $s$ modulo $g$ is already transitive within that residue. Translation by $s+\delta g$ thus has order $g/h$ modulo $26g$, so $\gcd(s+\delta g,26g)=26h$. These starts form a coset modulo $26h$. In particular the global first-start indicator has period $26h$. The $Lg+s$ consecutive empty start positions at the end of the interval give $Lg+s<26h$.

Here $L=10$, so $g/h\le2$. If $g/h=2$, $s/h$ is odd, contradicting $26\mid s/h+\delta g/h$. Therefore $h=g$, so $g\mid s$ and $1\le s/g\le15$. Every tile now lies in one residue modulo $g$. Each residue interval length is a multiple of 13. The $g$ lengths differ by at most one, so they agree and $g\mid n$. The start pattern in each channel has one first start per 26 sites and is $n/g$-periodic, hence $26\mid n/g$.

In the first 26 sites of a channel there must be one tile of each kind, with no tile crossing a period boundary: a crossing would repeat at the end of the entire finite interval. Testing the 15 possible relative shifts, disjointness, and both starts in this single cell gives exactly one choice for each orientation. The displacement and the two start offsets in units of $g$ are $(3,0,12)$, $(3,12,0)$, $(12,0,3)$ or $(12,3,0)$. Consequently, after independent translations, both outer supports have the form
$$ [0,g)\ \oplus\ 26g[0,n/(26g)). $$
Compress $r+26gj$ to $r+gj$ for $0\le r<g$. An ordinary physical difference uniquely determines $j'-j$ and $r'-r$, since $|r'-r|<g$. Each compressed nonzero lag therefore collects whole nonzero physical lag classes. The signed outer rows stay complementary and become binary rows on an interval of length $n/26$. The checker constructs a length-26 product for each of the eight surviving orientations and checks all 25 positive lags.

~~~sh
python3 weight13_product.py > .fold-run/weight13-product.json
cmp certificates/weight13-product.json .fold-run/weight13-product.json
~~~

This proof uses exact graph computations outside Lean. An independent implementation using occupancy masks and a separate strongly connected component routine reproduced every surviving cycle type and phase relation.
