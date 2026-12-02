# Compressed rank synchronization

Take any maximal rotation-elimination chain in a finite complete strict market, from the men-optimal to the women-optimal matching. Compress each man's list to his stable partners and assign ranks starting at zero. Suppose that at each fixed woman and rank, at most one man lists that woman at that rank.

**Each rotation moves men with a common prior rank. Each woman encounters the consecutive male ranks 0, 1, 2, … in chronological order.** The agents in a terminal matched pair have equal numbers of stable partners. In a globally maximizing profile the hypothesis forces every pair to be stable and all ranks to be complementary. At size eight such a maximizer therefore has exactly 268 stable matchings by the [Latin enumeration](../latin-half.md).

## Why ranks synchronize

A maximal chain visits every stable partner, with men's preferences worsening and women's improving. Each man starts at rank zero and increases his rank by exactly one when he changes partners. Write r(m) for the rank of his current partner. Inductively suppose each woman has seen precisely the ranks from zero through the rank of her current partner. This holds at the first matching.

At a transition, let σ(m) be the previous partner of m's new woman. For a moving man, write k = r(m). His new rank is k+1. If r(σ(m)) were greater than k, this woman would already have visited rank k+1. The rank uniqueness assumption would identify that visitor with m. But m has reached only rank k so far. Thus r(σ(m)) ≤ r(m), and a stationary man has equality. The finite permutation σ preserves the sum of the ranks. Equality follows at every man. In particular ranks are constant on each cycle. Each woman who changes partners now encounters precisely her next rank, which completes the induction. This proof allows simultaneous disjoint cycles of different ranks.

The distinct stable partners of a terminal man of rank k have the k+1 row ranks 0 through k. His terminal partner saw precisely the same k+1 ranks, each contributed by a different man.

## The maximality implication

Relabel each woman by her terminal partner and draw an arc i → j for every pair of man i and woman j absent from the chain. If man i and his terminal partner each have d stable partners, both the outdegree and the indegree of vertex i are n−d. A finite balanced directed graph containing an arc has a directed cycle. Indeed, an acyclic graph has a strictly increasing topological numbering on its arcs, while the sums of this numbering over arc tails and arc heads agree by balance.

A directed cycle would permit a final exchange along entirely unused edges. In the resulting profile, order visited partners by the extended history, forward for men and backward for women, and put unvisited pairs last. Every original stable matching survives: comparisons among old stable partners keep their relative order, and every man ranks each added or unvisited partner below his original assignment. The new endpoint is stable because each woman gets her favorite partner, and uses one of the previously absent edges. This strictly improves the count. A globally maximizing market therefore has no absent pair. [Endpoint argument](../history-decision.md)

The degree test itself applies without rank uniqueness. At either endpoint of a nonsaturated global maximizer, some matched man must have more stable partners than his partner, and another must have fewer. Equality at every matched pair would balance the absent arcs. The sum of the degree differences over an endpoint matching is zero.

Each participant in the saturated, rank-unique case has n stable partners. At a woman, male rank k coincides with her k-th visited partner counted from her least preferred partner, so the two ordinary one-based ranks of every pair sum to n+1. The male rank levels form perfect matchings by the column uniqueness hypothesis. Applying the same argument from the women-optimal endpoint with the two sides exchanged shows that a global maximizer outside the complementary-rank Latin class must have a compressed-rank collision on **each** side.

## Lean verification

`Synchronized.lean` models a chain by a sequence of bijections, its compressed zero rank at the start, unit increases when a man moves, and uniqueness of equal ranks at visited women. A finite chain is extended by repeating its last matching. The proof derives monotonicity, synchronized cycles, both endpoint degrees and saturation given a topological numbering on missing arcs. The row-rank injectivity needed to count degrees is required only on the man's visited partners. The interpretation of a maximal stable-marriage chain and the count improvement from appending a missing cycle are the mathematical arguments above.

Run `lake env lean Synchronized.lean` with the pinned Lean 4.19.0 package. All four printed declarations, including `History.saturated`, passed with only `propext`, `Classical.choice` and `Quot.sound`.
