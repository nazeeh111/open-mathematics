# Ádám’s conjecture for tournaments

> **Status for citation (2026-12-16, gap pair).** For all sufficiently large m, there is a pair of strong prime tournaments on n = 6200m + 21 vertices with the same labelled outdegrees and the same unique arc maximizing the drop in triangles, such that reversing this arc increases every upper tail of cycle lengths in one tournament and decreases every upper tail in the other. This is an asymptotic disproof of a general score rule, not a published conjecture; Adam's conjecture itself remains open for tournaments. The asymptotic transfer builds on Divoux and Wang (arXiv:2610.23755). No threshold on m is given, and no finite counterexample is verified. We have moderate confidence. Lean 4 checks supporting lemmas only (sign and scaling tables). This is an unrefereed preprint.
>
> Pinned commit: [`a74b354`](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/adams-tournaments) · Paper: [gap-pair.pdf](gap-pair.pdf) (blob `ce16a0a`) · [Construction and checks](gap-pair.md) · [How to cite](#cite)
>
[Paper (PDF)](dense-cuts.pdf) · [LaTeX](dense-cuts.tex) · [Source and certificates](dense-cuts-arxiv.tar.gz) · [Verification and references](dense-cuts.md) · [Lean 4](lean/dense/README.md)

**[Open in general](reversal-status.md)** · [Try changing one result](https://nazeeh111.github.io/research/adams-tournaments/) · [What is proved](joins.md) · [Where to resume](joins.md#where-to-resume)

**A 36% guarantee.** Suppose each player can reach every other by following wins. If there is a proper group containing at least 36% of the field that each outsider either beats in full or loses to in full, some game between outsiders can be reversed to reduce the total. The [disjoint path argument](joins.md) also applies in some prime tournaments after temporarily setting one player aside. It counts all cycles when that player returns. The two prime examples on 18 and 27 players stay prime after any single deletion.

[Paper](joins.pdf) · [LaTeX](joins.tex) · [Source and checks](joins-arxiv.tar.gz) · [All 120 reversals of the 16-player example](joins-counts.txt) · [Lean scope](joins.md#verification) · [Local matchings](windows.md)

Every nontransitive tournament through [order thirteen](thirteen.md) has an arc whose reversal strictly decreases the total number of simple directed cycles, counted once up to rotation. At arbitrary order, the [structural reductions](dense-cuts.md) apply also to prime tournaments.

Write $b(T)$ for the fewest backward arcs in a linear order. Every strong counterexample must have $b(T)>n/20$. Along any sequence of increasing orders it must also have $b(T)=o(n^2)$. In particular, a fixed positive linear lower bound on **either** minimum indegree or minimum outdegree suffices at large orders. Deleting $k$ vertices to obtain a transitive tournament would require $n\le 8k^2-6k+1$.

For sufficiently large tournaments with uniformly dense cuts, maximizing a diagonal scaling quotient gives a single reversal decreasing every upper tail of lengths. In large regular tournaments every arc works and also decreases each length at least $\log_{\pi/2}n+8$. The leading constant is sharp. Large regular and near-regular modules have reversals working in every exterior.

The [separator tests](basin-cuts.md) give six reversals that each strictly decrease **every length** in the prime examples of orders 18 and 27, where all three root reversals fail. Separate proofs cover an arbitrary number of separating vertices under degree conditions and cuts with dispersed backward arcs, even in the presence of exceptional vertices.

## The game that breaks the most cycles can leave more behind

In two prime tournaments on 43 players, the same game is used by more cycles than any other. Every score and every result involving those two players agrees. Flipping their game removes one triangle overall. Each individual length through 31 decreases in both. The two totals move in opposite directions. Each field still has 442 successful choices.

[![Changes at lengths 3 through 43 in the two prime tournaments](loads-example.svg)](loads.md)

Theorems 1.1 and 6.1 show that **any fixed number of the most heavily used games** can have independently prescribed signs in the total, even when each length up to a fixed positive fraction of the order decreases. The construction has many other games that work. This rules out a way of choosing the game and leaves the existence question open.

[Explanation](loads.md) · [Illustrated paper](loads.pdf) · [XeLaTeX](loads.tex) · [Source and checks](loads-arxiv.tar.gz) · [Reversal totals](loads-counts.txt) · [Lean scope](loads.md#verification) · [Interactive comparison](https://nazeeh111.github.io/research/adams-tournaments/#ranking)

## When triangle counts can guide a reversal

[Illustrated paper](windows.pdf) · [LaTeX](windows.tex) · [Source bundle](windows-arxiv.tar.gz) · [Explanation and verification](windows.md) · [Lean 4](lean/Windows.lean)

If one game belongs to **more than twice as many triangles** as every other game, flipping it reduces the total. Every smaller strict factor fails, even on arbitrarily large prime tournaments where flipping the leading game increases the count at every length. Equality at a factor of two is undecided.

![One fewer triangle but 16 more cycles after reversing the game from player 0 to player 1 in an eleven-player tournament.](windows-example.svg)

In an arbitrary order, use a consecutive group of players. If at most $k$ disjoint wins go from left to right at any cut through or bounding the group, then in a counterexample each game has at most $k\exp(O(\sqrt{\log(2k)}))$ triangles with the third player in that group, for $k\ge1$. This bound is independent of the size of the exterior. The proof gives separate decreasing games at prescribed vertices in a family of strong prime tournaments. The [score bound](windows.md) covers another regime in which the maximum triangle count is close to its lower bound.

[All 160 reversals by length](windows-counts.txt) · [Checks on the two prime obstructions](windows-check.txt)

## Four out-neighbors and a local choice

[Consolidated paper](shell.pdf) · [LaTeX](shell.tex) · [Source and checks](shell-arxiv.tar.gz) · [Verification](shell.md) · [Head table](shell-choices.txt)

Suppose $x$ has four out-neighbors, each of outdegree at least four. If at most six vertices are at directed distance two from $x$, one reversal among $x$ and its four out-neighbors strictly decreases the total number of simple directed cycles. The arc can be chosen without knowing the edges between second neighbors or the rest of the tournament. In a strong counterexample every degree-four vertex therefore has **at least seven second neighbors** in the corresponding direction.

The [independent check](shell-check.txt) verifies all 12,869 retained profiles and 780,672 profile and support pairs. In a [prime 14-vertex example](shell-direct.txt) with a shortcut on every arc, the selected reversal lowers the total from 2,406,282 to 2,278,846. The [obstruction tests](shell-controls.txt) distinguish actual decreases in the two prime basins from the scope of the theorem.

The unrestricted problem remains open, including the prime case with larger second neighborhoods and no two-step witness. [Status, evidence and contributions](reversal-status.md) · [Lean scope](lean/dense/README.md)

## Small directed cuts

[Paper](terminal-cuts.pdf) · [LaTeX](terminal-cuts.tex) · [Source and checks](terminal-cuts-arxiv.tar.gz) · [Verification](terminal-cuts.md)

Every cut with both shores of size at least three in a strong counterexample must have at least eight arcs in each direction. Every nonempty set of up to seven vertices must have at least four external in-neighbors and four external out-neighbors. Thus a three-vertex separator leaves first and last strong components of size at least eight each. The proof checks [3,024 terminal tournaments](terminal-cuts.txt) and [10,746,970 one-sided configurations](separator-side.txt). In the [order-18 example](terminal-basins.txt), the induced terminals give the wrong sign for the whole cut until exterior paths are counted.

## When both extreme scores fail

[Paper](extreme.pdf) · [LaTeX](extreme.tex) · [Source and checks](extreme-arxiv.tar.gz) · [Verification](extreme.md)

A vertex is stable when no incident reversal strictly decreases the total. For sufficiently large $n$ and $256\le D\le\epsilon n$, the maximum number of stable vertices in prime tournaments of order $n$ and score range at most $D$ lies between $(D-11)/4$ and $1+\lfloor D/2\rfloor$. The lower examples are self-converse. All incident reversals at the unique least and greatest scorers strictly increase every upper tail.

The [same strong prime tournament of order nineteen](extreme-count.txt) violates both [marked-path hypotheses](https://github.com/lefttosolve2/open-math-agents/pull/326220/files) with different seven-vertex markings. The base and both extensions have decreasing arcs. A [direct recount](extreme-direct.txt) checks all 551 reversals. The [two basin checks](extreme-basins.txt) give no stable vertex.

## A choice at order thirteen

[Paper](thirteen.pdf) · [LaTeX](thirteen.tex) · [Source and checks](thirteen-arxiv.tar.gz) · [Census and verification](thirteen.md)

For minimum semidegree four or five, take the converse if needed so the minimum is attained at an outdegree. From any such tail choose a head having at least two wins in the tail's out-neighborhood. Among these, every head maximizing its full outdegree works. There are [nine exceptions](thirteen-audit.txt) to the arbitrary eligible choice. All have proper modules. The unrestricted eligible choice already fails on a [prime tournament of order fourteen](fourteen-mark.txt) with vertex connectivity four. Both tests on the [two prime examples](thirteen-basins.txt) give descent.

## Rises in the score order

[Paper](sparse.pdf) · [LaTeX](sparse.tex) · [Source and checks](sparse-arxiv.tar.gz) · [Verification](sparse.md)

In nondecreasing outdegree order, let $G$ be the greatest rank increase along an arc. Near the tail of every such longest arc, a strong counterexample needs more than $G^{2-\delta}$ increasing arcs for each fixed $\delta>0$ and sufficiently large $G$. In particular $G=O_\epsilon(\operatorname{pw}(T)^{1+\epsilon})$ for every $\epsilon>0$, where $\operatorname{pw}$ is directed pathwidth. A local version can force descent at a specified vertex. It gives 22 decreasing arcs on a family of prime tournaments.

The [interval score tests](sparse-basins.txt) check all tie orders on the two prime basin examples. A unique maximizer can still fail at orders eight and eleven.

## Backward arcs in any order

[Paper](span.pdf) · [LaTeX](span.tex) · [Source and checks](span-arxiv.tar.gz) · [Verification](span.md)

In any vertex order take a rank interval of length $D$ contained in a backward span. Among the backward arcs meeting this interval, let $d$ be the most incident to any vertex. If no backward arc overlapping the interval in positive length is decreasing, then

$$D<d\,2^{450+20\sqrt{\log_2 d}}.$$

Consequently a counterexample of degreewidth $w$ must have maximum upward outdegree gap $O_\delta(w^{1+\delta})$ for every $\delta>0$. This applies without bounds on cut size or the number of exterior vertices. On an infinite prime family it locates a decreasing arc among 33 specified arcs. [Tests on the two prime tournaments](span-basins.txt) include orders where every candidate overlapping a short interval strictly increases the total.

## Strong components after arbitrary deletions

[Paper](components.pdf) · [LaTeX](components.tex) · [Source and checks](components-arxiv.tar.gz) · [Verification](components.md)

In a strong counterexample, delete any $k\ge1$ vertices. If the remaining strong components have orders $s_i$, then for every integer $b\ge1$,

$$\sum_i\min(s_i,b)\le 294912\,k\sqrt{b(b+\log(10k))}.$$

Only $O(k)$ components can have at least $\log(10k)$ vertices. The directed cycle rank of a growing strong counterexample must be $\Omega(\log n)$. The result applies to prime tournaments even when no small deletion leaves a transitive tournament. An infinite prime family distinguishes it from the earlier bounds. The [exact checks](component-basins.txt) also distinguish selecting one arc from testing a set of arcs.

## A choice from the outdegrees

[Paper](score-gaps.pdf) · [LaTeX](score-gaps.tex) · [Source and checks](score-gaps-arxiv.tar.gz) · [Verification](score-gaps.md)

Write $g=\max_{i\to j}(d_j-d_i)$ for the maximum upward outdegree gap. In sufficiently large nearly regular tournaments, every arc of gap at least $499g/500$ decreases every upper tail of cycle lengths, including both the total and the Hamiltonian count. The same choice inside a module decreases the total in every exterior and every upper tail when the ambient tournament is strong. On [both prime examples](selection-basins.txt) the rule selects six arcs, each decreasing every individual length.

## Why the maximum score gap can fail

[Paper](gap-pair.pdf) · [LaTeX](gap-pair.tex) · [Source bundle](gap-pair-arxiv.tar.gz) · [Construction and checks](gap-pair.md)

There are arbitrarily large pairs of strong prime tournaments with the same labelled outdegrees and the same unique arc maximizing the drop in triangles. The two endpoints have identical neighborhoods in both tournaments. Reversing this arc increases every upper tail of cycle lengths in one tournament and decreases every upper tail in the other. This holds for every arc within four percent of the maximum gap. For all sufficiently large m, the [two constructions](gap-pair.py) on n = 6200m + 21 vertices give an asymptotic disproof of a general score rule; no threshold on m is given, and no finite counterexample is verified. Other arcs still decrease the total in both.

## Local conditions in an arbitrarily large tournament

[Follow-up paper](unbounded-shores.pdf) · [LaTeX](unbounded-shores.tex) · [Source and tests](unbounded-shores-arxiv.tar.gz) · [Verification](unbounded-shores.md)

In a counterexample, every sufficiently large induced part $D$ of order $h$ with $b(D)\ge a h^2$ for fixed $a>0$ needs linearly many vertex-disjoint paths of length two or three leaving and returning to it. Each direction of its boundary has at least $\max\{c_a h^{3/2},h^2\exp(-C_a n/h)\}$ arcs. The same bound holds for the backward arcs between the parts in any order $P,D,Y$. The exterior has unrestricted size, and $D$ may have sparse internal cuts. There is also a quadratic bound for a regular part under a majority condition on exterior vertices.

The [finite checks](middle-checks.txt) test every split of the exterior in both prime examples. In each tournament exactly one split has only increasing backward reversals. The global existence question remains open.

## Moving letters of a transitive chain

[Paper](chain-packing.pdf) · [LaTeX](chain-packing.tex) · [Source and tests](chain-packing-arxiv.tar.gz) · [Verification](chain-packing.md)

Suppose deleting $k$ vertices leaves a transitive chain of length $m$. Place each deleted vertex at the number of chain vertices beating it. Let $W$ be the sum of the maximum distances to incorrectly oriented chain labels, with a minimum radius of one per deleted vertex. A strong counterexample must have $m\le65536\sqrt{kW}$. If every backward arc in an order has both ends among $k$ vertices, the whole tournament must have fewer than $11k$ vertices. The paper exhibits strong prime tournaments covered by the first test even when the quadratic bound on deletion size is inconclusive. The [two basin tests](chain-transfer.txt) report actual crossing signs and where the sufficient criterion stops applying.

## Long backward arcs and disjoint triangles

[Paper](long-arcs.pdf) · [LaTeX](long-arcs.tex) · [Source and tests](long-arcs-arxiv.tar.gz) · [Verification](long-arcs.md)

The [nested interval proof](long-arcs.md) applies to every deletion of $k$ vertices leaving a transitive chain in a strong tournament of order $n$. Without a decreasing reversal the chain has size at most $294912 k\sqrt{\log(\min(n,5k))}$. In particular, a strong counterexample has order $O(k\sqrt{\log(2k)})$ in its feedback vertex number and must contain $\Omega(n/\sqrt{\log n})$ vertex-disjoint directed triangles. An infinite family of strong prime examples meets the new test while both previous numerical bounds on chain size are inconclusive.

The proof tests a set of arcs. The [28 exact totals](interval-choice.txt) on a strong prime tournament of order eight show why its maximizing arc alone cannot be prescribed without the size condition.

## Earlier approaches

[Odd-cycle packings](odd-packing.md) determine mixed-cycle reversal profiles, and reflected triangles give exact lengthwise descent in every surrounding tournament containing the reflected module.

[Module size and exterior matchings](module-matching.md#high-cycle-lengths-and-arbitrary-upper-tails) force strict mean descent at the longest lengths and, for larger modules, in every upper tail.

[Separating vertices and cycle lengths](cut-vertex.md#strict-descent-in-the-mean-at-every-length). On the smaller side of a violated cut in a strong tournament, the mean reversal change is strictly negative at every length.

[A violated one-way cut](cut-vertex.md#strict-descent-on-both-sides-and-classification-of-stable-attachments) supplies decreasing pivot edges on both sides and reduces the classification of stable attachments to strong bases.

[Random fixed-degree attachments](pivot-shadow.md) yield a decreasing incident edge with probability tending to one uniformly over the base tournament and frozen incidences.

[All eight triangle orientations](triangle-switch.md#all-eight-orientations-of-a-directed-triangle) give an equivalent block-move formulation of the conjecture.

[Reflected triangles](reflected-triangle.md) give three decreasing reversals in regular extensions of unbounded order.

[Every fixed remainder](attachment-antichain.md) gives a uniform lower bound approaching one half for total descent at the distinguished edge of a random two-vertex attachment.

[Residual symmetries](endpoint-orbits.md) certify lengthwise descent even with shortcuts and give a uniform probability estimate for two-vertex attachments to arc-transitive cores.

[Switching and vertex extensions](switch-round.md) give lengthwise descent for every nontransitive switching of a tournament with feedback vertex number at most one and every two-vertex extension of a regular carousel.

In a [uniform random tournament](random-score-descent.md), asymptotically half the edges strictly decrease every cycle length simultaneously with overwhelming probability.

Every tournament of [directed clique number at most two](backedge-order.md) admits a strictly cycle-decreasing route to transitivity.

**Earlier results, 2 December 2026.** Every nontransitive tournament on at most eleven vertices has a cycle-reducing reversal. The same conclusion holds at arbitrary order if the vertices split into two transitive sets, if deleting at most three vertices leaves a transitive tournament, or if the tournament is round. The structural proofs produce a strict decrease for triangles and a weak decrease separately at each greater length. For cyclic Cayley tournaments the exact computation reaches order 19.

The unrestricted question remains unresolved in this investigation. The status check found the tournament statement listed as open. Thomassen's Theorem 1 gives counterexamples among oriented graphs. His construction leaves pairs nonadjacent, and his introduction explicitly singles out the tournament restriction. Adding the missing edges changes the cycle and reversal counts. [Open Problem Garden](https://www.openproblemgarden.org/op/adams_conjecture) · [Left to Solve, exact statement](https://lefttosolve.com/p/opg-adams-conjecture) · [Thomassen (2023)](https://doi.org/10.1016/j.jctb.2023.01.005)

## Structural results

The [edge comparison and round tournament proof](structure.md) inject newly created cycles into destroyed cycles of the same length. The [feedback vertex and partition arguments](feedback.md) locate an edge for which the injection misses a triangle. The Paley tournament of order seven shows why existence of such an edge fails in general.

## Exhaustion through nine vertices

A smallest counterexample is strongly connected. All cycles are internal to strong components, and reversing an edge inside one component leaves every intercomponent edge pointing forward in the original condensation order. A decreasing reversal in any cyclic component therefore suffices.

For a strong tournament of order at least three, put a minimum-outdegree vertex first. Its outdegree lies between one and ⌊(n−1)/2⌋ for order n, by averaging. Place its out-neighbors next, followed by its in-neighbors. Order each group along a directed Hamilton path. Such a path exists by insertion. Insert a new vertex before the first vertex it beats, or append it if it beats none. All edges incident to vertex zero and all successive edges within either group are now fixed. Enumerating all other bits covers a labeling of every strong tournament. Rejecting an orientation when another vertex has smaller outdegree preserves coverage. The reflected Gray code toggles the bit indexed by the trailing-zero count of each successive positive integer.

For an arc from v to w, count all simple paths from w to v to obtain the number of destroyed cycles. Count paths from v to w and subtract the direct edge to obtain the number created. Distinguishing the reversed edge removes cyclic rotation ambiguity. The recursion takes the direct final edge when present and otherwise or additionally branches over each possible next unused internal vertex. The maximum possible path count for one ordered pair through order nine is at most 13,700 (sum of ordered subsets of seven vertices), so signed integer arithmetic suffices.

Compile the [checker](tournament_check.cpp) and compare its output to the [saved transcript](bounded.txt). The second column counts tested encodings, including isomorphic repetitions. At order nine, all 9,124,765 tested encodings admit a strict reduction. The program prints outgoing adjacency masks and exits with failure if the test ever finds a candidate.

```sh
c++ -O3 -std=c++17 tournament_check.cpp -o check.local
./check.local > replay.local
diff -u bounded.txt replay.local
```

The [Lean Paley-seven check](lean/module-seven.md) verifies the finite module profile and internal cycle comparisons for one instance of the module theorem.

The [circulant calculation](circulants.md) uses a separate subset recurrence and records the extremal changes. [Lean verification](lean/README.md) documents its scope and trust assumptions.

## Unrestricted order ten

The [one-vertex extension check](order-ten.md) starts from all 191,536 nine-vertex isomorphism types and adds a vertex of positive minimum outdegree in every possible way. In all 15,581,512 retained encodings some incident reversal gave strict descent. Sinks are covered by strong-component reduction to smaller orders. Thus every nontransitive tournament through ten vertices satisfies the original all-length statement.

## Unrestricted order eleven

The [double-extension census](eleven-degree-full.md) covers all order-eleven tournaments that survive strong-component, degree, and shortcut reductions. All 30,061,247 surviving encodings had a strictly decreasing incident reversal at the final vertex. An [independent score-sequence enumeration](eleven-degree.md) also shows that every edge of every regular eleven-vertex tournament decreases the count when reversed.

## Unrestricted order twelve

The [marked optimization](twelve.md) treats all remaining degree-four and degree-five cases. On the indicated marked arcs the sharp minimum decreases are 1,084 and 5,462 cycles. Independent integer counting covers the labelled masses and direct cycle counts check every extremal witness. The [smaller-order control](smaller.cpp) also gives a second route through eleven.

## Where the minimum-degree rule holds and fails

At positive minimum outdegree at most three, some outgoing reversal strictly decreases the total at every order. The cyclic degree-three case uses an injection on paths with disjoint exterior runs. [Proof](minimum-neighborhood.md) · [Lean scope](lean/degree-three.md)

At degree four, the [sum of the outgoing changes can already be positive](minimum-neighborhood-four.md), even though individual outgoing edges still decrease in that example. At order 20 the prescribed-pivot rule fails: a minimum-outdegree vertex of degree seven has no decreasing incident reversal. The full edge census still finds 73 decreasing reversals elsewhere. The failure can also occur at a unique minimum-outdegree vertex with all incident changes strictly positive. [Construction and edge certificates](min-pivot-search.md) · [Independent order-20 count](minimum-neighborhood-obstruction.md)

## A failed averaging argument

Choose a directed triangle uniformly and reverse one of its three edges uniformly. This always reduces the *expected* triangle count by exactly one. Indeed, for an edge u → v the triangle-count change is outdegree(u) − outdegree(v) − 1: the old and new triangles correspond to the two opposite kinds of two-edge paths between its endpoints. Summing around any triangle cancels the degrees.

For the total count this averaging argument fails. The [nine-vertex fixture and independent cycle enumerator](triangle_drift.py) give 198 cycles and 14 triangles. Across the 42 equiprobable triangle-edge choices the sum of changes is +162, so the mean is +27/7. Reversing 1 → 4 nevertheless destroys a net 122 cycles. Run `python3 triangle_drift.py` to reproduce the [counts](triangle-drift.txt). Thus even a distribution that guarantees an expected triangle decrease can increase the expected total.

## Substitution and the search for a counterexample

A module is a vertex set whose members have identical relations to each outside vertex. Any tournament containing a nontransitive module of order at most nine has a single internal reversal that strictly decreases the number of triangles and weakly decreases every other length count, regardless of the number or orientation of the outside vertices. The proof combines a structural reduction with exact profile comparisons on 332 remaining rooted types. [Coverage proof, program and transcript](module-bound.md)

For any module size, an edge works strictly in every surrounding tournament precisely when it decreases the internal total and never increases the number of ordered tuples of disjoint paths for any tuple size. Two transitive exterior chains suffice to test the necessity of each inequality. [Proof of the criterion](universal-module.md)

Even when a quotient edge gives a decrease, expanding a single quotient vertex to a chain can turn that same edge into an increase. The explicit five-vertex example changes sign when a single vertex is doubled. In the other direction, a module of arbitrary internal orientation forces descent once it is sufficiently large relative to a fixed exterior and its contracted vertex lies on a directed triangle. The proof selects an exterior edge using a maximum matching. [Substitution formulas and matching bounds](transitive-substitution.md)

[Paley examples](paley.md) test arc-transitive tournaments, for which one exact comparison decides every edge. At orders 23 and 27 each edge reversal decreases every length count. At order 27 it removes a net 639,984,868,537,710,205 cycles. The same note proves that each edge in a doubly regular tournament decreases the count at any fixed length once the order is sufficiently large as a function of that length. This estimate leaves the longest cycles uncontrolled.

For any fixed nontransitive quotient with transitive blocks whose sizes grow along a fixed positive integer ray, some boundary reversal eventually decreases the total. The proof compares two exponential generating functions at their common smooth pole. For a regular quotient and equal growing blocks, every boundary representative eventually decreases it. [Asymptotic theorem](chain-rays.md) · [Exact finite search on Paley substitutions](paley-chains.md)

## Tests on a vertex deletion and on three cyclic blocks

Deleting a vertex turns all its incident reversal comparisons into single-vertex moves across a cut whose weights count simple paths. If the deletion leaves an arc-transitive base and the new vertex has both an in-neighbor and an out-neighbor, one incident reversal strictly decreases the count at every feasible length. The [cut proof and counter-tests](pivot-cut.md) include an eight-vertex strong tournament where a specified cyclic vertex has no decreasing incident edge. [Lean verification scope](lean/pivot-cut.md)

If three copies of any nonempty tournament form blocks A → B → C → A, some cross-edge reversal decreases the total, with no hypothesis on cycles inside a block. The proof sums over all edges in one block pair and telescopes using counts of disjoint paths. The [three-copy proof and exact matrix checks](apex_cayley.md) also establish descent for arbitrary one-vertex extensions of all cyclic Cayley tournaments through order 19. A [conditional extension to unequal blocks](cyclic-unequal.md) identifies a sufficient log-concavity condition.

An [exhaustive ordering test](potential-order.md) checked every tournament type through order nine. The edges with nondecreasing reversal cost always formed an acyclic graph. The same conclusion has a proof at every order when deleting one vertex leaves a transitive tournament. The ordering property fails in an infinite family, including [prime, 3-strong tournaments with a two-edge shortcut at every arc](score-basin-harden.md). An additional exact check excludes all Cayley tournaments on the nonabelian group of order 21. [Targeted searches at orders 10–16](trap-search.md) record all-edge recounts for selected witnesses and the limits of the sampling.

## A score-preserving obstruction

A counterexample must increase its total cycle count by at least three whenever all three edges of any directed triangle are reversed. The switch preserves every outdegree. Thus a nontransitive tournament maximizing the total among realizations of its score vector always has a decreasing single edge. The [exact identities](triangle-switch.md) and [direct verifier](triangle_switch.py) give both the sum over the triangle and a comparison for each of its edges across the two cyclic orientations. [Lean verification of the orientation identities](lean/triangle-switch.md)

## Limits of ordering and separator arguments

The 18-vertex [ordering counterexample](score-basin-W.md) contains a directed triangle whose three reversals each add 5,213 cycles. A [27-vertex example](score-basin-harden.md) also passes the shortcut test at every arc and remains strongly connected after any two deletions. Its root triangle reversals each add 60,139,915 cycles, while 84 other reversals decrease the count. Both constructions extend to infinite families. The original existence question survives these counterexamples to the stronger ordering property.

A strong tournament with a cut vertex always admits an incident decreasing reversal. A comparison of two path counts decides which side of the cut supplies one. The [one-vertex proof](cut-vertex.md) has a [Lean verification of the path bounds](lean/cut-vertex.md). The [two-vertex proof](separator-two-complete.md) handles every strong tournament with a separating pair, using the two distinct entrance marks on cycles that visit both pivots. Consequently a smallest counterexample would stay strong after any two vertex deletions. Its [minimum directed cut](minimum-arc-cut.md) has at least four arcs, and a four-arc minimum cut must isolate a single vertex.

For growing transitive blocks, a [rank-dependent score](chain-ranks.md) determines the limiting gain/loss ratio for two specified interior endpoints. For equal chains over a regular quotient, half the cross-edges decrease the count in the limit. At equal limiting scores the leading approximation alone cannot decide the sign. [Exact tied-rank tests and three-block bounds](tied-ranks.md)

Two further proposed selection rules fail. The [score-class search](score-basin.md) finds a strict local minimum for triangle switches where every single arc decreases the total. In a [17-vertex tournament](peak-edge.md) the unique edge contained in the most cycles has zero change when reversed.

## Five-edge cuts and large modules

Every strong tournament with at most five backward arcs across a partition into two nonsingleton shores has a decreasing reversal. If κ is the vertex connectivity of a strong counterexample, every cut with two nonsingleton shores must have at least ⌈5κ/3⌉ backward arcs. At five arcs the equality conditions leave one shape, for which a finite comparison gives a strictly negative sum of reversal changes. [Cut bound](minimum-cut-ratio.md) · [Five-edge proof and exact counts](five-fork.md) · [Six-cycle cut case](six-cycle-cut.md)

For a proper module M, consider the exterior vertices beaten by M and those beating M. If the maximum number t of disjoint arcs from the former to the latter is positive, **2|M| ≥ 3t−1** guarantees a decreasing exterior reversal. By the 36% theorem and the small-module theorem, every proper module of a strong counterexample through order 27 would be transitive. [New comparison](joins.md) · [Earlier matching proof](module-matching.md) · [Earlier refinement](module-tuple-bound.md)

## Regular tournaments

The [paper](dense-cuts.pdf) proves uniform strict descent of every upper tail at every arc of every sufficiently large regular tournament. The conclusion for individual lengths has a sharp logarithmic transition. The proof uses the derivative of a complex cycle-counting estimate. [Results and checks](dense-cuts.md)

For regular tournaments of order at least five, the sum of all edge-reversal changes is negative separately at lengths four and five. This argument does not sum over all lengths: the clockwise tournament of order 13 already has a positive sum at length six. Exact all-length comparisons find a decreasing reversal at every edge in several tested regular families. [Identities, scope and reproducible counts](regular-sign.md)

## A bound for every nontransitive score sequence

Fix a labeled outdegree vector and any two vertices of equal prescribed outdegree. In at least a fraction 1/2+1/(2(n−2)) of its realizations, reversing the edge between those two vertices strictly decreases the total. The mean decrease is at least one cycle. This bound applies to every nontransitive score sequence and leaves individual realizations unresolved. [Conditional counting proof](score-fibers.md)

Every regular two-vertex extension of a vertex-transitive tournament has a specified reversal that strictly decreases each cycle-length count. A [paired construction](paired-extension.md) gives a second unbounded regular family by allowing arbitrary incidences at one base vertex.

## Remaining question

A smallest counterexample would have at least fourteen vertices, with all indegrees and outdegrees at least four, and it would remain strongly connected after any two vertex deletions. The bounded minimum-degree result at order ten has a counterexample at order twenty as a prescribed-pivot rule. Every vertex in it would have cyclic in- and out-neighborhoods, by the transitive-neighborhood argument and its edge-reversed dual. One remaining case has a shortcut at every arc, at least seven arcs in either direction on every cut between nonsingleton shores and at least eight when both shores have at least three vertices. Through order eighteen a smallest counterexample must remain strong after any three deletions. The seven-vertex example already requires a different comparison from the length-preserving injection. The open asymptotic case has subquadratic feedback arc number and no large region located by a positive limiting prefix cut. On every cut with $q>0$ backward arcs some vertex is incident to more than $\sqrt q/18$ of them. The [verification record](dense-cuts.md) gives the additional restrictions after deleting arbitrary vertices. None of the finite enumerations gives an upper bound on the order of a smallest counterexample.

## Regular tournaments and induced minors

Every arc reversal in every regular thirteen-vertex tournament removes at least 36,493 cycles, with equality attained. [Enumeration and coverage proof](regular-completion.md)

Further partial results cover [doubled tournaments](double-imbalance.md), [paired cycle lengths in carousels](carousel-descent.md), [signed minors and reversal coefficients](carousel-minors.md), [the mean over arcs of cyclic substitutions](regular-mean.md), and [short lengths in regular two-vertex extensions](regular-endpoint-lengths.md).

Two directed triangles connected by a matching that preserves cyclic order (or its complement) admit six decreasing internal reversals whenever each exterior vertex is uniform on each triangle. [Boundary counts and proof](orbit-pair.md)

The opposite cyclic orders also force descent for every exterior. Consequently any counterexample has no nonidentity automorphism moving at most eight vertices. [Compensation proof](orbit-pair.md#compensation-when-both-exterior-paths-exist)

[Any two disjoint directed triangles](triangle-pair.md) with the exterior uniform on each admit a decreasing internal reversal, for all 512 orientations between them.

With one cyclic and one transitive triple, [506 of 512 cross orientations](triangle-chain.md) force descent for arbitrary uniform exterior incidences. The six residual orientations reduce to an exact comparison of exterior path counts.

[All 512 mixed-triple orientations](triangle-chain.md#every-transitive-exterior) have descent for every transitive exterior. An exact twelve-vertex example shows the selected chain reversal itself can increase the count.

The selected mixed-triple reversal also works with [arbitrary monochrome strongly connected components](triangle-chain.md#ordered-monochrome-blocks-with-arbitrary-internal-tournaments) in a binary-labeled exterior.

A [signed disjoint-path theorem](colored-linkage.md) proves descent in the two residual mixed-triple cores for every binary exterior.

[Neutral path endpoints](neutral-linkage.md) extend the selected reversal to ordered three-type exteriors and give an exact factorization for a neutral prefix before an arbitrary binary exterior.

Every sufficiently large regular tournament has a decreasing edge for each [odd length cutoff up to one tenth of √(n log n)](regular-collision-window.md).

Every Hamiltonian tournament through order nine has [one reversal decreasing every upper tail of cycle lengths](hamilton-tails.md).

Every [uniquely Hamiltonian tournament](unique-hamilton.md) admits two reversals that strictly decrease every cycle length.

[Proportional chain expansions](chain-robust.md) retain simultaneous upper-tail descent after any bounded number of arc changes.

[Fixed exceptional vertices](chain-exceptions.md) with uniform incidence to each growing chain also preserve simultaneous upper-tail descent in strong expansions.

[Any fixed number of exceptional vertices](arbitrary-exceptions.md) may have arbitrary incidences at every chain rank.

The [limiting density of common upper-tail descents](chain-density.md) holds uniformly for comparable growing chains.

Every proper module of a strong counterexample occupies less than [9/25 of the vertices](joins.md). The [earlier bound](module-short-paths.md) used short paths inside the module.

Through order nine every [nearest transitive target](median-descent.md) has a strictly cycle-decreasing shortest route.

The [unique longest backward edge](median-longest-obstruction.md) can increase the total at a median order with exactly one backward triangle.

[One exceptional vertex permits shortest lengthwise descent to every nearest target; two suffice to defeat longest-first at order eleven.](median-apex.md)

Deleting [four vertices to obtain a chain](feedback-four.md) permits strict total-cycle descent to transitivity while preserving that deletion set. The [transitive-module threshold](transitive-run-threshold.md) gives further tests for larger deletion sets.

[Matchings at both ends of a transitive remainder](boundary-matching.md) force common upper-tail descent for arbitrary middle incidences, including a regime with unbounded feedback number.

## Cite

```bibtex
@misc{AbdulHadi2026TournamentsGapPair,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Identical scores and opposite effects of arc reversal in prime tournaments},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit a74b35411980e7a84a0ff5a30eed9ea5ec312ae7},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/adams-tournaments},
  note         = {Software Heritage: swh:1:dir:888f91d4516df6498cc71c469a1d9b363b2026c2;origin=https://github.com/nazeeh111/open-mathematics;anchor=swh:1:rev:bfb5c3c5485b08bee48c68d0f61a86b1cf41222d;path=/problems/adams-tournaments/}
}
```
