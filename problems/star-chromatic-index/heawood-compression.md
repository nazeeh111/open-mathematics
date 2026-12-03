# Eliminating the seventh color on the Heawood graph

**Partial result, 3 December 2026.** The Heawood graph admits a star seven-edge-coloring whose distance from the closest star coloring with six colors is exactly **six edge changes**. Changing one or two edges cannot even reach another star coloring with the same seven-color palette. A sequence of two steps changing three edges at a time reaches six colors. If cost is measured by the number of original color classes allowed to change, the exact minimum is **three**, even on every finite cover with the coloring pulled back. These are costs from a specified coloring.

The [original seven-color theorem](https://arxiv.org/abs/1011.3376) already records that the Heawood graph has a star six-coloring. The [problem record](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) and the [2026 Halin graph paper](https://doi.org/10.3934/math.2026124) give the status of the general conjecture. The construction below tests whether an arbitrary seven-coloring can be improved by local changes.

## The coloring and its nearest six-coloring

Use left vertices Lᵢ, right vertices Rᵢ, and edges LᵢRᵢ₊𝑑 for d=0,1,3 modulo seven. Order edges first by i=0,…,6 and then by the displayed d order, starting IDs at zero. Give the three edges at Lᵢ colors i, i+3 and i+2 modulo seven. The following words are in that edge order.

| Coloring | Word |
| --- | --- |
| Initial seven-coloring | 032143254365406510621 |
| Intermediate seven-coloring | 361143254365406510621 |
| Six-coloring at distance six | 361143254365416312621 |
| Six-coloring changing only edges originally colored 0,1,2 | 231543254365416526631 |

The first change affects the three edges at L₀. The second affects IDs 13,15,17. Each row passes the properness and four-edge checks. The example is symmetric under simultaneously translating the vertex indices and colors. When eliminating a color it therefore suffices to eliminate 0. The distance comparison uses the original color names. Any coloring with at most six colors can be renamed into six of the original seven while preserving all existing agreements.

For the lower bound, IDs 0,13,17 of color zero must change. At distance at most five, at most two of the other eighteen IDs can change. For each possible choice of two such IDs, fix the remaining sixteen edges and try all completions on the five free IDs from colors 1,…,6. Reject equal colors on incident IDs or disallowed alternating windows as soon as both equalities hold. None completes. A separate component-based enumeration checked all 153 choices and rejected all 48,036 proper full assignments counted over the choices. An exhaustive test on each pair of edge IDs also excludes any nontrivial change of at most two edges from the starting coloring with colors 0,…,6.

There is a direct obstruction to single-edge recoloring. For each of the 21 edges and each of its six other possible colors, the certificate specifies an incident pair or an alternating four-edge window created by that change. Every other edge in its witness has a different original color from the recolored edge. Even changing the other members of that original color class arbitrarily cannot remove this witness. [Lean certificate](HeawoodFrozen.lean)

## Why changing two original classes cannot eliminate a color

Release classes 0 and b, retaining all other edges, and allow *all six* remaining colors on every released edge. Inspect each released edge using only constraints whose other entries are fixed. In the following table every listed edge is forced to color b. In each row the forced colors and the unchanged edges already contain a violation. The replay computes the singleton sets and checks the contradiction.

| b | Forced edge IDs |
| --- | --- |
| 1 | 0,13,16,20 |
| 2 | 2,6,13,17 |
| 3 | 0,5,9,13 |
| 4 | 0,4,12,17 |
| 5 | 0,7,11,17 |
| 6 | 10,13,17,18 |

These forces hold on every finite cover. An incident pair or simple four-edge window can be lifted through any specified lift of an edge in it. The unchanged base-edge colors therefore force the same values in each sheet, and the ensuing forbidden window lifts as well. Conversely, the last word of the first table lifts to a star coloring. Each of its two-color components is a path of at most three edges, whose inverse image is a disjoint union of copies. Thus the three-class minimum is exact on every cover.

## Exchanges that stay within two colors

A different operation picks two names a,b and reassigns edges already bearing either name using just those two names. Construct a graph on these six edge IDs. Join incident IDs to enforce different colors. Also join the first and third edges in an oriented four-edge window if these edges bear a,b in either order and the second and fourth edges both bear the same fixed color outside {a,b}. Include both orientations. Across any link, either both assignments flip or neither does. This is sufficient: properness is preserved and the subgraph formed by a,b is unchanged. Every new forbidden window involving a third color would give one of the recorded links.

For every pair the graph is a tree on six vertices. For example, for 0,1 its links are 0–3, 0–20, 3–17, 13–16 and 16–17. Thus on the base graph every star-preserving two-name operation amounts to a global permutation of color names. Iteration can never reduce the palette from this starting coloring.

On a d-sheet cover the link graph consists of d copies of the base tree. Indeed every incidence link and every separated link transports its two edge IDs along a specific path between edge midpoints. The replay deduplicates paths up to reversal, and there are exactly five such paths for each pair. Every link upstairs arises this way, since the base has girth six and a nonbacktracking four-edge projection is simple. A cover of a tree splits into copies. There are exactly 2ᵈ binary reassignments from the initial lifted coloring for the chosen pair, each preserving its two class sizes because every tree contains three edges of each original color. This statement describes the first binary operation on a cover.

## A distance bound on covers

Write D for the minimum number of changed edges needed to eliminate one color on a d-sheet cover. Then

    3d + ceil(3d/2) ≤ D ≤ 6d.

The upper bound lifts the six-edit witness. For the lower bound eliminate 0, as cyclic translation gives the same base certificates for each possible eliminated color, regardless of symmetries of the cover. All 3d original zero edges change. For each lifted zero edge and its proposed replacement, fix one obstruction involving that edge and otherwise only nonzero edges. At least one of those other lifted edges must also change. The following compact certificate gives the *other* IDs of the obstruction in columns for proposed colors 1 through 6.

| Root | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 1,3,5 | 2 | 1 | 10,12,14 | 2,6,7 | 14 |
| 13 | 16,11,15 | 8,12,6 | 8,12,5 | 8 | 15 | 14 |
| 17 | 3 | 1,2,9 | 1 | 16,3,4 | 15 | 16,18,3 |

For each entry the replay verifies the conflict and reads the path from the root edge to each of the other IDs along the witness. Across all eighteen entries, any particular nonzero ID is reached by at most two different rooted edge sequences. A fixed lift of a nonzero edge determines at most one root for each such sequence, by unique reverse path lifting. Charging one changed nonzero edge per zero edge therefore requires at least ceil(3d/2) additional changes. The bound applies at arbitrarily large girth by taking [successive finite covers](contraction-covers.md).

The base distance need not scale by the covering degree. For a connected double cover switch sheets on base IDs 14,16,19 only. At each base edge use the following two colors in order of the sheet at its left endpoint:

    54 33 42 11 44 33 22 55 64 33 66 55 44 21 16 55 12 26 66 32 11

Direct checking gives a six-coloring differing on eleven of the 42 edges, strictly improving the twelve edits obtained by lifting a nearest base coloring. The witness gives an upper bound of eleven on this cover. Further covers of it preserve the same upper bound of eleven edits per 42 edges, including at arbitrarily large girth.

## Reproduction and scope

Run `python3 heawood_compression.py` and `lean HeawoodFrozen.lean` (Lean 4.33.1). The Python replay checks the distance, three-class threshold, link trees and charging certificate. Lean uses kernel evaluation to verify the starting coloring and all 126 obstructions, including simplicity and the possible closing edge of a square. The distance and general cover arguments are outside the Lean proof. The universal problem still requires a six-color construction for every subcubic multigraph or an uncolorable graph with a certificate.

Nazeeh Abdul-Hadi specified the conjecture, the multigraph and certificate requirements, and the repository workflow. OpenAI Codex constructed the example and proofs, wrote the checks, and independently reviewed the obstruction and distance calculations. No priority claim is made.
