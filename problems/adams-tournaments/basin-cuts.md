# Reversals on the two prime basin obstructions

A pivot triangle can have *all three* of its reversals strictly increase the total, even in a prime tournament with a large transitive ordering of parts after deleting that triangle. The [18-vertex](score-basin-W.txt) and [27-vertex](score-basin-harden-check.txt) certificates are examples. Here is a comparison that works on both and on arbitrary completions of their first few vertices.

## A three-vertex separator

Write $R=\{0,1,2\}$ and use one of the following two tournaments $H=R\cup A$ in outgoing bit masks on labels $0,\ldots,h-1$.

| $h$ | Rows starting at label zero |
| --- | --- |
| 6 | 26 52 41 18 36 9 |
| 9 | 218 436 361 146 292 73 282 116 169 |

Within each group of three labels, adding one modulo three is a simultaneous automorphism. Let the whole tournament be strong, with nonempty exterior $X$ and $A\to X$. The edges between $X$ and $R$ and all edges within $X$ are free. For $d=0,1$ consider the three separate reversals
$$
 F_d=\{i\to h-3+((i+d)\bmod 3):0\le i<3\}.
$$

**Theorem.** For each $F_d$, the sum of the changes is strictly negative for every upper tail of cycle lengths. If at least ten arcs go from $X$ to $R$, this is true for every individual length from three through the full order. If the simultaneous rotation on $H$ extends to an automorphism of the whole tournament, the corresponding strict conclusions hold for each of the six arcs individually.

The mean conclusion alone allows the best member of the triple to depend on the threshold. For the total one obtains a decreasing reversal in each of the two disjoint triples even without a symmetry assumption.

## Proof and small computation

Use the margin *before minus after*, summed over the three separate reversals. Fix an unordered collection of $k$ disjoint nonempty directed words in $X$, to be the maximal exterior runs. Their interiors and directions are fixed. They are distinguishable even when their allowable neighbors agree. Cycles confined to $X$ never contribute. A gained cycle uses a new step into $R$ from $A$. Each exterior run must also end with a step into $R$. The heads are distinct by simplicity, so $k\ge3$ gives no gains.

For $k\le2$ compress each word to one symbol. It can follow any member of $A$ and the subset of $R$ that beats its first letter. It must be followed by a member of $R$ beaten by its last letter. Sum separately over the choice of this successor for each symbol. Every admissible cycle chooses exactly one. This gives $2^3\cdot3=24$ possible patterns per symbol. No symbol can be adjacent to another symbol. The two-symbol case uses the 300 unordered pairs with repetition since interchanging names preserves the counts. Repeated patterns still have two labeled symbols.

For a fixed pattern let $p_s$ be the margin for cycles using all symbols and exactly $s$ core vertices. A cycle here must contain at least three positions in the compressed graph. A compressed digon has no tested step, so it contributes zero even if expansion would give length at least three. With $m$ exterior letters the actual length is $s+m$. The table gives the minima, over patterns and the indicated cutoffs, of the total, $\sum_{s\ge j}p_s$ for $0\le j\le h$, and $p_s$ for $3-k\le s\le h$.

| $h$ | $d$ | $k$ | Total | Tail | Single |
|---|---|---|---:|---:|---:|
|6|0|0|0|0|0|
|6|0|1|13|1|1|
|6|0|2|0|0|0|
|6|1|0|−3|−3|−6|
|6|1|1|13|3|1|
|6|1|2|0|0|0|
|9|0|0|12|0|−3|
|9|0|1|447|60|1|
|9|0|2|0|0|0|
|9|1|0|21|21|−9|
|9|1|1|451|68|1|
|9|1|2|0|0|0|

The [checker](basin-cuts.cpp) computes the entries twice. For each marked arc $i\to j$, enumerate simple paths $j$ to $i$ with sign $+1$, and $i$ to $j$ with sign $-1$, excluding the direct step. Require all symbols. The second calculation enumerates entire cycles by least vertex before and after actually reversing the arc. It checks equality separately at every $s$. Both algorithms keep all other arcs fixed. Even four times the sum of the distinct words on eleven letters is below $4e\,11!$, so signed 64-bit arithmetic suffices. [Transcript](basin-cuts.txt)

There is a directed path covering $X$ whose last vertex beats a member of $R$. Take a longest such path, which exists by strong connectivity. If any unused vertex can be inserted at the start or between consecutive vertices, it contradicts maximality. Otherwise every used vertex beats every unused one. An unused vertex beating $R$ can then be appended. If none does, no arc leaves the unused set, impossible. Here and in the insertion argument, beating a member of $R$ suffices.

The one-symbol term for that spanning word has a strictly positive tail through every possible length. Only $h=6,d=1$ can have a negative zero-symbol tail. Its loss is at most three and only matters at a threshold at most six. At such a threshold the one-symbol cutoff is at most five, so the tail includes both $p_5$ and the final $p_6\ge3$. This gives strictness. The other terms with exterior words are nonnegative.

For a length $\ell\le h$, each arc from $X$ to $R$ gives a distinct singleton-word and successor choice contributing at least one at $s=\ell-1$. Ten such contributions exceed the largest possible zero-symbol deficit of nine. For $\ell>h$ use a suffix of the spanning path of length $\ell-h$ at $s=h$. This proves the individual-length assertion. An extending rotation makes the three margins in each triple equal.

## Exact tests

The [scaling checker](dense-cuts.py) reads the saved tournament rows, verifies the core and all boundary orientations required above, checks strong connectivity and the rotation, and checks the marked triples against the maximizers of the scaling ratio. It finds 24 and 36 arcs from the exterior to the root, respectively. Thus *each* of the six maximizers decreases *every* length in both examples. The marked totals below are independent direct checks of the original objective using the saved reversal certificates.

| Order | Total | Change at each root arc | Arc | Total after reversal |
|---|---:|---:|---|---:|
|18|188,912,652|+5,213|$0\to4$|130,964,131|
|27|190,993,844,628,354|+60,139,915|$0\to7$|146,698,461,879,967|

The [length replay](basin-lengths.py) computes the total at each length before and after reversing representatives of the three orbits. It uses disjoint path counts in the ordered components outside the root. Its [complete vectors](basin-lengths.txt) verify both the failing root choice and the two successful triples. The [transfer replay](separator-transfer.py) tests the independent $k$-pivot criterion of Section 13 on both inputs. At order 27 the two eligible splits give total changes −1,058,144,796,914,271 and −1,037,214,907,763,934. At order 18 the sampled split has only three neighbors on one side, below the required six. [Counts](separator-transfer.txt)

The [selection controls](selection-check.py) also check nonempty cuts of the sorted indegree prefixes before and after omitting the three pivots, measuring all changes in the full tournament. These orders are below the dispersed-cut thresholds. See the [verification record](dense-cuts.md) for a separate prime family where approaching the largest logarithmic quotient need not give descent.

Run in this directory with C++17 and Python 3.10 or later.

```sh
c++ -std=c++17 -O3 -Wall -Wextra basin-cuts.cpp -o basin-cuts.local
./basin-cuts.local > basin-cuts-replay.local
diff -u basin-cuts.txt basin-cuts-replay.local
python3 -B dense-cuts.py > dense-cuts-replay.local
diff -u dense-cuts.txt dense-cuts-replay.local
for t in basin-lengths separator-transfer selection-check near-maximum; do
    python3 -B "$t.py" > "$t.local" && diff -u "$t.txt" "$t.local" || exit 1
done
```

## Certifying the scaling comparisons

Let $M=I+2A_T$ for the zero-one adjacency matrix. The normalization by $n$ in the paper does not affect the ordering. Positive diagonal scaling balances this matrix on a strong tournament, as in the proof of the scaling lemma. The proof of existence only uses strong connectivity. The factors are unique up to reciprocal global scalars.

The test takes a candidate integer vector $b$ from rounded iterations and chooses $a_i=1/(Mb)_i$ exactly. Thus $D=\operatorname{diag}(a)M\operatorname{diag}(b)$ is row-stochastic. Write $\epsilon$ for the sum of absolute column errors, $p$ for the least positive entry and $B=8\epsilon/p^2$. The test requires $B<1$. All error checks are rational.

Write the exact column factor as $b_i e^{z_i}$ and let $R=\max z_i-\min z_i$. Along the segment to this scaling put
$$
 f(t)=\sum_i\log\left(\sum_j D_{ij}e^{t z_j}\right)-t\sum_j z_j.
$$
Then $|f'(0)|\le\epsilon R$ and $f'(1)=0$. Its second derivative is the sum of the row variances of $z$ under the tilted row probabilities. For $tR\le1$, each positive probability is at least $p/e$. A maximum column and a minimum column share a positive row by the diagonal and the edge between them. That row alone gives $f''(t)\ge p^2R^2/e^2$ by the pairwise variance identity. Integrating to $\min(1,1/R)$ for $R>0$ gives $\min(R,1)\le e^2\epsilon/p^2\le B$. Thus $R\le B$.

The exact logarithmic ratios $\log(a_i^*/b_i^*)$ differ from the candidate ones by $-z_i-\log\sum_j D_{ij}e^{z_j}$, of spread at most $2B$. To certify a strict comparison of ratios $y>x$, check $(y-x)/y>2B$ since $\log(y/x)\ge(y-x)/y$. Use $4B$ instead for a comparison of two quotients of ratios. Every equality needed here follows from a checked automorphism. These tests certify the rankings in [the transcript](dense-cuts.txt) without any assumption about the rate of convergence of scaling or an asymptotic threshold at orders 13, 18 or 27.
