# Cycle descent after adjoining vertices

**Partial theorem.** Every nontransitive tournament obtained by switching a tournament with feedback vertex number at most one admits a reversal that strictly decreases the number of triangles and weakly decreases the number of simple directed cycles of every other length. The same conclusion holds after adjoining any two vertices to a regular carousel tournament of any odd order at least three. All orientations incident with the added vertices are allowed.

## A cycle of shortcut-free edges

Call an arc $u\to v$ *clean* if there is no two-step path from $u$ to $v$. A *return* is a two-step path from $v$ to $u$. For a clean arc, reversing it weakly decreases each cycle count. Indeed the other part of each newly created cycle has the form $u,x_1,\ldots,x_s,v$. Cleanness implies $v\to x_1$ and $x_s\to u$, so the same interior gives a destroyed cycle. The interior is ordered by starting just after the distinguished arc, making the injection well-defined up to rotation. A return makes the decrease strict at length three since no triangle is created. See [the endpoint injection](structure.md).

Consider a cyclic sequence of distinct vertices with clean arcs from each vertex to its successor, in a base tournament. At least one arc has a return. In fact the number of returns at a clean arc $u\to v$ is $1+d^+(v)-d^+(u)$, by partitioning the other vertices according to their relations to the endpoints. Summing yields the cycle length.

For each added vertex $x$, mark the cycle vertices by a circular binary word, writing 1 when the cycle vertex beats $x$. It gives a shortcut at precisely the steps 1 to 0, and a return at precisely the steps 0 to 1. Two consequences follow.

* If all nonconstant words are identical, there is a clean arc with a return in the extended tournament. For a nonconstant word take any step from 0 to 1. If every word is constant, the original clean arc with a return survives. This covers one arbitrary added vertex.
* Suppose the cycle has odd length $q$ and every arc already has a return. A word with $s$ ones obstructs at most $\min(s,q-s)$ arcs, since every drop uses a different one and a different zero. Two distinct nonconstant words therefore obstruct at most $2\lfloor q/2\rfloor=q-1$ arcs. At least one clean arc retains its original return. Repetitions of either word, constant words, and edges among added vertices have no effect on this conclusion.

In the regular carousel on $q=2h+1$ vertices, vertex $i$ beats its next $h$ successors modulo $q$. The out-neighbors of $i$ other than $i+1$ are also beaten by $i+1$, so the consecutive arcs are clean. Their endpoints have equal outdegree, giving exactly one return at each. This proves the second assertion.

## Switching a tournament that becomes transitive after a vertex deletion

Switching a subset reverses every arc with exactly one endpoint in that subset. Restriction commutes with switching. Delete an exceptional vertex so that the original remaining vertices are in transitive order. In the switched core put the unswitched vertices first, then the switched vertices, preserving the original order within each block. Each vertex beats the later vertices of its own block followed cyclically by the earlier vertices (in the original order) of the other block. These form an initial interval of its cyclic successors.

If the core is cyclic, restrict this circular order to a nontrivial strong component. The interval property persists under deletion. Every vertex in the component has an out-neighbor and so beats its immediate successor. Each such arc is clean. Indeed, if $u\to x\to v$ with $v$ immediately following $u$, then the interval of successors beaten by $x$ reaches $v$ through $u$, a contradiction. A vertex outside this component has uniform adjacency to it by strong connectivity and cannot supply a shortcut. Apply the single-word conclusion to the exceptional vertex.

If the switched core is transitive, use its linear order. A 0 to 1 step in the exceptional vertex's incidence word gives a return at a consecutive core arc, which has no shortcut. If there is no such step, the word is a string of ones followed by zeros, so inserting the exceptional vertex at that boundary yields a transitive order. This exhausts the cases, including an originally transitive tournament.

## Limits and reproduction

Two eight-vertex examples place exact limits on the clean-arc argument. The first adds two vertices to a switched transitive six-vertex tournament. The second adds three to the regular five-vertex carousel. In each example **every arc has a shortcut**. Direct enumeration gives respectively 397 and 424 simple directed cycles, with 21 and 24 strictly decreasing reversals among the 28 choices. Thus these examples delimit the proof method and satisfy the conjecture themselves.

Run `python3 switch-round.py` from this directory. The [checker](switch-round.py) reconstructs both cores, tests every arc for a shortcut and recounts every reversal with each cycle rooted at its least vertex. It also checks all labelled two-vertex attachments to the five- and seven-vertex carousels and all one-vertex attachments to switchings of a six-vertex transitive order. The [transcript](switch-round.txt) lists the fixture rows and every reversal difference.

[SwitchRound.lean](lean/SwitchRound.lean) verifies that two Boolean words of common odd period cannot obstruct every step. Apply its theorem to the periodically extended words, with the initial index chosen arbitrarily. [Shortcut.lean](lean/Shortcut.lean) verifies the ordered-interior comparison. The tournament reductions and their composition with these lemmas are proved here in prose. The unrestricted tournament assertion remains open. Status checked 2026-12-03 against [Open Problem Garden](https://www.openproblemgarden.org/op/adams_conjecture), [Left to Solve](https://lefttosolve.com/p/opg-adams-conjecture) and [Thomassen's oriented-graph disproof](https://doi.org/10.1016/j.jctb.2023.01.005).

A separate Codex reviewer reconstructed both extension proofs and checked the switching argument. The result guarantees a single improving reversal. Iteration inside the same family would require a closure argument.
