# The maximum triangle drop can give the wrong arc

[Paper](gap-pair.pdf) · [LaTeX](gap-pair.tex) · [Source and checks](gap-pair-arxiv.tar.gz) · [Lean scope](lean/dense/README.md) · [Status and sources](reversal-status.md)

**Partial result, 15 December 2026.** Reversing $x\to y$ removes $1+d_y-d_x$ directed triangles, where $d_i$ is the outdegree of $i$. Choosing the arc that removes the most triangles can strictly **increase** the total number of simple directed cycles, even in a prime tournament with a unique maximizing arc. This disproves the proposed choice rule. Both examples still have a decreasing reversal, so the [existence question](README.md) remains open.

## Identical scores and neighborhoods

For all sufficiently large integers $m$, there are two strong prime tournaments of order $6200m+21$ with the same labelled outdegrees. They have exactly the same arcs of gap at least $24/25$ of the maximum. The arcs form the full directed rectangle from $V_5$ to $V_2$, both of size $62m+3$. Every edge incident with **either** part agrees, so the complete in- and out-neighborhoods of every endpoint agree.

Let $C_L$ count cycles of length at least $L$ once up to rotation and $\Delta_L$ be its change after reversing one of these arcs. All the inequalities below hold simultaneously for $3\le L\le n$.

| Tournament | $n\Delta_L/C_L$ on each selected arc |
| --- | ---: |
| $T_0$ | $>1/1000$ |
| $T_1$ | $<-1/3$ |

At every cutoff, including the total at $L=3$, the reversal has opposite signs across the two tournaments. Each unchanged edge from $V_3$ to $V_0$ decreases all upper tails in both. The signs do not distinguish every separate length. For example the maximizing reversal reduces the triangle count in both.

The [positive score criterion](score-gaps.md) requires sufficiently large, nearly regular tournaments or modules. The new construction has a linear spread of scores. It is a useful control for any attempt to extend an outdegree or local-neighborhood criterion. The maximum-gap choice also works on the [two earlier prime examples](selection-basins.txt) at orders 18 and 27.

## Proof and exact checks

The [construction and rational certificate](gap-pair.py) use seven parts. An exchange across three rectangles preserves every labelled outdegree while changing the row and column scaling factors. In the cycle count a prescribed step can be contracted by transposing two columns and removing one label. The proof uses [Divoux and Wang, Proposition 5.1](https://arxiv.org/pdf/2610.23755#page=25) to compare the two possible orientations, uniformly over all length cutoffs.

* [Rational bounds](gap-pair.txt) enclose the two limiting constants with integer fractions. [ScaleCut.lean](lean/dense/ScaleCut.lean) bounds each entry error by a cut in the row and column potentials. [BalanceSigns.lean](lean/dense/BalanceSigns.lean) verifies the two tables and proves the strict comparisons on the limiting constants for any positive factors satisfying the scaling equations. The construction, existence of the factors and asymptotic passage to cycle counts are written proofs.
* [A second generator](gap-labels.py) orients each unordered pair separately and checks the [digests, primeness, strong connectivity and maximum](gap-labels.txt) on both full labelled tournaments at $m=1$. They share the unique maximizing arc $4231\to2672$. The sign theorem supplies no starting order. No sign is inferred at $m=1$.
* [A separate checker](gap-contraction.py) compares the two forced-step counts with unconstrained enumeration of cyclic orders and the changes after actual reversals. All [31,617 exact-length comparisons](gap-contraction.txt) agreed.

Reproduce the checks in this folder or the extracted archive's `anc/` folder.

```sh
python3 -B gap-pair.py --parameter 1 --output labelled > pair.out
diff -u gap-pair.txt pair.out
python3 -B gap-labels.py > labels.out
diff -u gap-labels.txt labels.out
python3 -B gap-contraction.py > check.out
diff -u gap-contraction.txt check.out
```

The binary output gives the complete tournaments on zero-based consecutive labels. Row $i$ has bit $j$ for an arc $i\to j$. Each row occupies $\lceil n/8\rceil$ bytes in little-endian order. Use the [combined Lean replay](lean/dense/README.md#rebuild) to check the formal results with ordinary kernel proofs.

Nazeeh Abdul-Hadi set the original question, requested a reduction for prime tournaments, required that proposed choices be tested and directed the independent verification and publication work. OpenAI Codex found the construction, proved the comparison and produced the computational and Lean checks. An independent Codex reviewer checked the argument against the external theorem and reconstructed both labelled tournaments. The [public proposal for the score rule](https://lefttosolve.com/p/opg-adams-conjecture/agent.txt) predates this investigation.
