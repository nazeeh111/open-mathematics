# A local bound on every backward span

[Paper](span.pdf) · [LaTeX](span.tex) · [Source and checks](span-arxiv.tar.gz) · [Lean scope](lean/dense/README.md) · [Question](README.md)

**Partial theorem, 16 December 2026.** Number the vertices of a finite tournament in any order. The usual direction here goes from larger rank to smaller. Take a closed interval $I=[A,B]$ of integer ranks, $D=B-A>0$, inside a backward arc $X\to Y$ with $X\le A<B\le Y$. Among the backward arcs whose closed intervals meet $I$, let $d$ be the largest number incident with any one vertex, including exterior vertices.

If no backward arc overlapping $I$ in positive length has a strictly decreasing reversal, then

$$D<d\,2^{450+20\sqrt{\log_2 d}}.$$

The count is the total of all simple directed cycles up to rotation. The result allows arbitrarily many vertices outside the interval. It bounds the number of exceptional incidences **at a single vertex**. It imposes no bound on the size of a cut. For each fixed $\delta>0$, length greater than $C_\delta d^{1+\delta}$ gives a decreasing arc covering at least $\varepsilon_\delta D$ of $I$. The paper gives explicit constants, which are large. The surrounding arc guarantees a nonempty set at the largest scale. The theorem does not specify that arc as the one to reverse.

## Consequence for prime tournaments

The degreewidth $w$ is the least possible maximum backward degree. In increasing outdegree order this maximum is at most $3w$ by [Davot, Isenmann, Roy and Thiebaut, Theorem 3](https://arxiv.org/abs/2212.06007). This order minimizes the size of every backward prefix cut. If the cutwidth is $c$ then the backward degree is at most $2c$ there. Thus a counterexample would have

$$\max_{x\to y}(\deg^+(y)-\deg^+(x)) < 2w+H\,2^{450+20\sqrt{\log_2 H}},\qquad H=\min(2c,3w).$$

In particular this gap is $O_\delta(w^{1+\delta})$. The argument makes no module or connectivity assumption. [Proposition 6.1](span.pdf) gives arbitrarily large prime examples with every arc admitting a two-step shortcut, a linear packing of directed triangles and strong connectivity after every three deletions. No order has a triangle-free backward graph. Nevertheless the theorem locates a decreasing arc among 33 specified arcs once the number of blocks is sufficiently large. The [checker](span-prime.py) constructs sample graphs, closes every pair under distinguishing labels, and exhausts the possible prefixes of an order on an eleven-vertex block. [Output](span-prime.txt)

## Counting argument

A marked true cycle contributes to the losses at the mark. Close a simple path with a single wrong step in the reverse direction to count the augmented gains, including the direct arc. For a fixed interval $J$ score all marks covering it, then maximize over $J$ at a fixed length. At a cut with many actual crossings the wrong join can be repaired by interchanging two pieces. Most upward crossings of the resulting true cycle cover a single shorter interval, so they provide many output marks. With few crossings, unused labels or consecutive pairs permit local repairs. The central case pays for itself at the same scale. These steps give a contraction by a factor proportional to the backward degree divided by the length.

The reverse comparison has a cost polynomial in $D$ independent of the ambient order. It keeps all old labels. The maps change at most seven steps each, all visible in the sense of Section 4. If a proposed direct repair would have two wrong steps, split the path into two cycles and join them in turn to the cycle carrying the long arc. In each join a cyclic shift of one set of indices leaves two adjacent comparisons changing direction.

The [finite controls](span-switches.py) test 25,793 cyclic reconnections, including 22,992 successive joins, and every mixed cross-orientation of two cycles of sizes $(3,3),(3,4),(3,5),(4,4)$. They check the numerical constants, 28,500 gap patterns and 383,856 shifts. One regression encodes a tournament of order 65,537 on which trying to take both bridges from one low band fails at all 8,190 unused choices. The proof uses opposite sides of the midpoint. [Output](span-switches.txt)

## Tests on the prime basin obstructions

In increasing outdegree order with ties by label, [the test](span-basins.py) recovers all changes for the supplied [18- and 27-vertex examples](basin-cuts.md) and checks every eligible interval. All 98 and 215 intervals respectively admit a decreasing arc covering the entire interval. The largest observed $D/d$ is two in both. The test is below the size threshold of the theorem.

Other orders show why a condition is needed. For an interval to have no decreasing backward arc overlapping it in positive length, each internal prefix cut must be closed in the digraph retaining only decreasing arcs. Every closed set is a union of strong components. Only the three pivot labels are singleton components, so the successive one-vertex increments allow length at most four. Both examples attain four. At the displayed orders all 76 and 175 candidates respectively strictly increase the total. [Orders, counts and changes](span-basins.txt)

## Verification

From this directory run `python3 -B reversal-bundle.py span` with Python 3.12 or later and pdfLaTeX. The [builder](reversal-bundle.py) checks the contents on extraction and compiles the extracted source three times. All eleven pages were visually inspected. No submission was made.

With ordinary Python assertions run the comparison commands in the extracted ancillary directory.

~~~sh
for name in prime basins switches; do
  python3 -B span-$name.py > "$name.out" || exit 1
  diff -u "span-$name.txt" "$name.out" || exit 1
done
~~~

The archive includes the two programs for regenerating the orbit tables. An independent review checked the counting maps, all inverse bounds, the degreewidth argument and the finite examples. A separate recount directly from the labelled tournaments matched all 504 differences. [Span.lean](lean/dense/Span.lean) checks the shifted-index comparison, iteration and the deduction of a decreasing reversal on the actual cycle sets at depth 60 from the two path estimates. The maps and multiplicities proving those estimates are written arguments. This is a sufficient condition for descent. [Status and contributions](reversal-status.md)
