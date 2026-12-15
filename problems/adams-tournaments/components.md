# What vertex deletion must leave behind

[Paper](components.pdf) · [LaTeX](components.tex) · [Source with checks](components-arxiv.tar.gz) · [Lean scope](lean/dense/README.md) · [Question and related results](README.md)

**Partial result, 15 December 2026.** Take a strongly connected tournament $T$ on $n\ge3$ vertices. Write $C(T)$ for the number of simple directed cycles, summed over lengths 3 through $n$, counted once up to rotation. If no single reversal strictly reduces $C(T)$, then for **every** deletion of $k\ge1$ vertices and every integer $b\ge1$, the orders $s_i$ of the remaining strong components satisfy

$$\sum_i\min(s_i,b)\le294912\,k\sqrt{b(b+\log(10k))}.$$

The sum credits a component of order $s$ with at most $b$ vertices. Some consequences follow by changing $b$.

* At $b=1$ the number of components is $O(k\sqrt{\log(2k)})$, with no restriction on their sizes.
* At $b=\lceil\log(10k)\rceil$ there are at most $420000k$ components with at least $b$ vertices. The smaller components together contain at most $420000kb$ vertices.
* If $r$ is the directed cycle rank then $n\le\lceil\log(10n)\rceil\,420001^r$. In particular $r=\Omega(\log n)$ along any sequence of growing strong counterexamples. In the rank recursion, processing all large components in one round increases the cumulative number deleted by at most a constant factor.

## Why the statement applies to prime tournaments

A strong component of $T-X$ need not be a module of $T$. The vertices in $X$ can distinguish arbitrary pairs within it. The [earlier interval argument](long-arcs.md) used a transitive remainder. Here only the arcs **between** successive components need to go forward. Choosing one representative per component would lose cycles through the omitted vertices.

The proof uses the real directed paths. Mark up to $b$ vertices in each component. An eligible mark already used on a path can move with the whole initial or final part of its run in that component. Two pieces from different components can be joined in order. The first and last components of a gap between visits to $X$ are protected, so the old word can be restored. Counting possible old positions and varying how many pieces move gives the estimate between nested intervals in Lemma 4.1. The final insertion in Lemma 5.1 makes the inequality strict at some single arc.

Proposition 6.1 gives strong prime examples, with unbounded minimum semidegree and a shortcut at every arc, where the bound at $b=1$ holds for every deletion. Allowing $b$ to grow proves descent. The examples have linear feedback vertex number and satisfy neither the two boundary degree requirements nor the dispersion requirements of [Sections 13 and 14 of the earlier paper](dense-cuts.pdf). The constants in this example are asymptotic.

## Testing the choice of arcs

In both [prime examples](basin-cuts.md), deleting the root triangle leaves ordered strong components. For each marking by a nonempty subset of each component, vary the cut and allow every tie in the maximization of Section 2. Count each attainable pair of marking and arc $f$ once. The last column is the **largest** total change summed over the separate reversals in the associated set $F_0$.

| Order | Markings | Pairs | Increasing choices of $f$ | Largest sum |
|---:|---:|---:|---:|---:|
| 18 | 16,807 | 52,896 | 6 | −77,136,641 |
| 27 | 9,529,569 | 59,288,124 | 456 | −137,266,454,551,257 |

The [enumerator](component-basins.cpp) uses the exact coordinates and the original orbit tables. Its [output](component-basins.txt) includes the choices with all marks and an increasing maximizer in each basin. No ties in the **cycle change** occur. Neither example meets the size threshold of the theorem.

An independent calculation checked the numbers by counting the possible pivot scores and testing only the extreme components. An interval strictly contained in another cannot maximize the objective. In $F_0$ the component arcs leaving each pivot form a prefix and those entering it form a suffix. A positive triangle arc can be charged to the nonempty suffix at its head when it covers the left window, and otherwise to the nonempty prefix at its tail. The three triangle arcs have distinct heads and distinct tails. The largest nonempty prefix or suffix sums are $-77141854$ and $-137266514691172$. Adding at most one triangle increase per nonempty group gives the displayed upper bounds. Equality is attained by marks $\{3,4,6,9,12,15\}$ with $17\to0$ and cut $22/8$, and marks $\{3,4,9,12,15,18,21\}$ with $23\to0$ and cut $26/8$, respectively.

The sign of the sum is not automatic. On a [prime tournament of order seven](selection-basins.txt) the entire set $F_0$ has eight increasing reversals. The original total is 98, while reversing $0\to1$ gives 66. The [checker](selection-basins.py) directly counts every reversal, tests primeness and also checks each difference by endpoint paths.

## Verification

The [builder](reversal-bundle.py) uses Python 3.12 or newer and pdfLaTeX. Run `python3 -B reversal-bundle.py components` here. It packs one self-contained `amsart` source with an inline bibliography and ancillary files, compares every extracted member with the intended input, then compiles only the extracted source. The last log must be clean. All 11 pages of the supplied PDF were checked visually. No arXiv submission was made.

From `anc` in the extracted archive, use ordinary assertions, Python 3.10 or newer and a C++17 compiler supporting `__int128`.

~~~sh
python3 -B selection-basins.py > selection.out
diff -u selection-basins.txt selection.out
python3 -B component-moves.py > moves.out
diff -u component-moves.txt moves.out
c++ -O3 -std=c++17 score-basin-W.cpp -o base18
./base18 > base18.out
diff -u score-basin-W.txt base18.out
c++ -O3 -std=c++17 score-basin-harden-all.cpp -o base27
./base27 < score-basin-harden-check.txt > base27.out
diff -u score-basin-harden-all.txt base27.out
c++ -O3 -std=c++17 component-basins.cpp -o component-basins
./component-basins > components.out
diff -u component-basins.txt components.out
~~~

All these outputs matched. The [move tests](component-moves.py) specify a tournament on 147,464 vertices by explicit rules and exercise the moves and inverse operations on selected words. They [recover 1,188 inputs](component-moves.txt). This checks examples of the maps. The proof of the multiplicities is in the paper.

[Components.lean](lean/dense/Components.lean) checks the connections with variable-length pieces, the product and numerical estimates, and the final implication from explicit counting inequalities to descent. The existence of the cut, the counting inequalities and the rank argument are written proofs. Independent Codex reviewers checked the transfers and inverse costs, the prime family, the rank deduction, its premises and the two finite tests. Clarifications specify the bound for an interval intersecting the selected span and the restrictions on distant pivots.

## Scope and attribution

The obstruction still includes tournaments in which small deletions leave one large strong component. The theorem gives no general upper bound on the order of a counterexample. The [status and source check](reversal-status.md) concerns the precise tournament statement.

Nazeeh Abdul-Hadi selected the problem, the focus on prime tournaments and the counting convention, and requested testing against the obstructions, independent review and reproducible publication. OpenAI Codex developed the argument, examples, implementation, Lean files and manuscript. The [Lean credits](lean/dense/README.md#attribution) identify the adapted public definitions and prior path comparison.
