# A lower bound on the number of deletions needed to reach five colors

**Theorem.** Let G be a finite simple subcubic graph with girth at least
15k+1, where k≥1. If there exists a set S of at most k vertices whose
deletion leaves a star five-edge-colorable graph, G is star six-edge-colorable.
The vertices may be adjacent, at intermediate distances or in different
components. Forests have infinite girth.

Begin with the deleted set S. As long as two components of G[S] can be
joined by a path of length at most 15 with all internal vertices outside S,
add its internal vertices to S. Each step merges components and adds at
most 14 vertices. After at most k−1 steps there are at most 15k−14
vertices in S. Therefore G[S] is an induced forest, and each tree has
diameter at most 15k−15. Isolated deleted vertices are allowed.

Every cut edge has a different endpoint in G−S. A shared endpoint would
give a length-two connection between different trees or a cycle through one
tree of length at most 15k−13. Distinct cut endpoints in G−S have distance
at least 14 there. Otherwise join them by a shortest path of length at
most 13 and include their two cut edges. If their inside ends belong to
distinct components this contradicts termination. Within one tree the
unique inside path completes a cycle of length at most
(15k−15)+13+2=15k, including the case of equal inside ends.

Give each tree of G[S] a separate leaf for each of its cut edges. Use the [three-transfer forest gluing lemma](rare-color-tree.md).
The exterior five-coloring supplies its sixth, vacant name everywhere.
The lemma chooses a strong coloring of the forest and its cut leaves
together with the exterior transfer schedules. Opposite flanks of a cut edge have disjoint palettes, excluding an
alternating window passing internally through that edge. A window meeting
joins only at its ends lies in a checked pendant coloring on one side.
This produces the asserted coloring.

Consequently any graph of finite girth g with no six-coloring needs at
least floor((g−1)/15)+1 vertex deletions before it admits five colors
(for g≤15 this just says at least one). The same count applies to edge
deletions: choosing one endpoint per deleted edge gives a vertex set of
size no larger and leaves a subgraph of the edge-deleted graph. A separate
[rare-color bound](rare-color-tree.md) gives a stronger estimate when a
six-coloring of a one-vertex deletion is already available.

The constant in the *forest separation step* has a precise limitation.
On a cycle of length 15k choose k holes spaced by 15. Any proper induced
forest containing the holes leaves exterior runs of at most 14 vertices.
A one-vertex run has a repeated cut terminal. In any longer run the two
cut ends are at distance at most 13. The whole cycle cannot be the forest.
Hence no choice of forest meets this attachment lemma's hypotheses at
girth 15k. Cycles themselves have star colorings with at most four colors.

Run `python3 forest_deletions.py` to reconstruct the forests and final
colorings on three cubic-vertex deletion patterns in a graph of girth
96, and to check the equally spaced cycle controls. [Implementation](forest_deletions.py)
