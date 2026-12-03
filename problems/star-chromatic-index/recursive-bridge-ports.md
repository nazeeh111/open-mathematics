# A bridge can require recoloring arbitrarily far into its shore

**Partial result, 3 December 2026.** Fix a radius r and girth g. There is a finite, connected, simple, bridgeless graph B of girth at least g, cubic except at one degree-two vertex x, with a prescribed star six-edge-coloring such that adding a single pendant edge at x requires changing an old edge beyond radius r. Yet B with the pendant edge admits a star six-coloring. For fixed g the construction uses O_g(2ʳ) vertices and forces at least ceil((r+1)/3) changed old edges. The lower bound applies to the final coloring with unrestricted intermediate steps.

Joining two copies at their ports gives a simple cubic graph with exactly one bridge and girth at least g. It admits a star six-coloring. Prescribing the constructed coloring on both shores forces the stated repair on **each** side of that bridge. This identifies a limitation of local induction in the [one-bridge reduction](pendant-repair.md). The [problem record](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) and [Halin graph paper](https://doi.org/10.3934/math.2026124) concern the open universal assertion.

## Alternating paths at a pendant edge

In a star-colored rooted tree branch, designate a pendant edge as its cap. Let its color be a. For each b different from a, record the number of edges *after* the cap on the maximal alternating a,b path proceeding into the branch. That number is 0, 1 or 2. Write, for example, 0[1:1,2:2] for cap 0 with one additional edge for color 1 and two for color 2. Omitted entries are zero. Write k(b) for the entries of a state s and l(a) for those of another state t with cap b.

Identify the leaf ends of two branches. They fit together precisely if a and b differ and k(b)+l(a)≤1. Indeed the only new two-color component that spans both branches has length 2+k(b)+l(a), which may be at most three. To add a new parent cap in color c, also require c different from a,b and k(c),l(c)≤1. The new state has positive entries 1+k(c) at a and 1+l(c) at b. All other color pairs live on the old branches. Conversely the stated bounds are necessary because the branches are trees and their alternating paths concatenate without repeated vertices.

Apply this rule to every pair of states in two families, keeping all possible outputs. Every state used below is realizable with its cap fixed: for each positive entry j attach a fresh arm of length j, colored b for length one and b,a for length two. Different arms use different first colors, so the small tree is star.

## Two families that reproduce themselves

Let A consist of 0[1:1,2:2]. Let B consist of 0[1:2,2:2] and 3[1:1,2:1]. In each ordered list take its first state as the original coloring. The entries in this table are color permutations of A and B. The last column is exactly the result of merging the two child families and adding a cap.

| Left child | Right child | Parent |
| --- | --- | --- |
| 1[4:2,5:2] or 3[4:1,5:1] | 2[0:1,3:2] | A |
| 1[0:1,4:2] | 2[0:1,5:2] | B |

For the first row the alternative cap 3 is incompatible with the right branch. With caps 1,2, colors 3,4,5 fail the length bounds, leaving 0 with entries 1,2. In the second row the permitted cap colors are exactly 0 and 3. Both parent original states arise from the original child states.

Use two copies of the B family at the root with the following color permutations:

    left:  0[2:2,3:2] or 4[2:1,3:1]
    right: 1[4:2,5:2] or 2[4:1,5:1]

The original cap colors 0 and 1 coexist when the root has no pendant. With these choices every remaining color has an entry 2 on one side, excluding the new cap. Each other child pair is incompatible: the sums for caps (0,2), (4,1) and (4,2) are respectively 2, 2 and 2.

Build r levels by expanding each family using its row, relabeled at every step. At the frontier realize its original state by the fixed small tree above. Before adding a pendant, the original colors fit at every merge. Let root-incident edges have level one. Permit arbitrary changes to all old edges through level r and freeze the rest. At depth zero the possible frontier states are just the original ones. The two row equations inductively bound all states at each higher merge by the advertised family. At the root no pendant color succeeds. Every expanded branch has two children and every terminal gadget is of constant size, giving O(2ʳ) vertices. All leaves have depth greater than r.

For the edit count, take a minimum-size set of old changes that yields a star coloring of the tree with a pendant. On those edges and the new edge, link two if their distance in the line graph is at most three. This support must be connected. Otherwise revert any component that omits the new edge. Every incident-edge or four-edge constraint meeting a reverted change has either its original colors or no other changes outside that component, hence remains satisfied. A changed edge of level at least r+1 is at line-graph distance at least r+1 from the new edge. Connectedness gives the stated lower bound on the number of old edits. Restricting any larger graph's solution back to this tree preserves the lower bound.

## Completion without changing the obstruction

We give details to retain simultaneously the hard original coloring, an independent global extension and arbitrarily large girth. First complete the tree to one with cubic internal vertices other than the root. Each deficient internal vertex in a terminal gadget has one child, a leaf. Give it a second leaf edge in a color outside its parent's palette and different from its existing child edge. No alternating window ending in that edge can go through the old leaf, and the choice excludes a window going through its parent. The root is unchanged. For the second coloring, take the tree with the pendant and greedily strong-edge-color it with colors 0,…,4. At the root use distinct colors. Give each subsequent pair of child edges distinct colors outside the palette at the preceding parent. This prevents equal colors at edge distance one or two. Equivalently, strong-color the tree first and give the pendant the spare color 5. We use this latter choice so no other tree edge has color 5 before padding.

At a leaf, either coloring has an incoming edge of color c and its parent has a three-color palette P containing c. If necessary take at least one expansion level before using this construction, so original leaves do not have the root as parent. A strong extension at that leaf uses outgoing colors u,v distinct and outside P. This also works for the original star coloring: any new alternating path reaching the old tree through the incoming edge would require one of the new colors at its parent. If two sibling leaves are both expanded, a path through them has the same protection. The child states are (Q,u),(Q,v) where Q={c,u,v}.

Any two initial leaf states in the two colorings can be made identical on the same binary extension after three levels, allowing the left and right child assignments to differ between the two colorings. There are 60 pairs (P,c). Start with the diagonal of the 60-by-60 state space. At each step accept an ordered pair of states if each can be expanded so that both corresponding child pairs were accepted at the preceding step. The exact counts at levels 0 through 3 are 60, 420, 1800 and 3600. The [finite check](synchronized_padding.py) enumerates every permitted extension. Further common levels can be added freely. Use at least four common levels for separation. The resulting tree has two colorings with the same terminal colors and parent palettes at every leaf, and no added edge near the hard root. The second coloring accepts a pendant of color 5 at its root, with color 5 absent at its two neighbors.

Take d copies of this padded tree, for a sufficiently large odd multiple of three chosen solely as a function of g. For each original leaf position, put a cycle through the d corresponding leaves, one per copy. Join the roots of all but one copy in pairs by new edges. The designated root remains degree two. In the initial coloring use the hard coloring on the designated tree, the second coloring on every other tree, and color the new root-pair edges 5. These edges form a matching. A two-color path through one internally has length at most three because neither adjacent old root branch continues with color 5. A window ending at such an edge was already tested by the pendant coloring. For the global extension use the second coloring on every tree and color the new pendant 5.

Give each leaf cycle a periodic three-color word using the colors outside its common parent palette P. This works for either coloring. Each off-cycle incidence at those leaves has the same color t∈P. A window through a single cycle edge internally is protected because the next edge past either occurrence of t, if in the tree, has a color in P. A window ending with one cycle edge and three tree edges is protected by the same disjointness at the parent. Two consecutive cycle edges followed by a tree edge already have three colors. Two tree edges between cycle edges can occur at sibling leaves, where both tree colors are in the same parent palette. A window using three cycle edges and a tree edge includes the extra color t. These checks exhaust mixed windows. Distinct leaf cycles have disjoint vertex sets and the new root-pair edges are far from them.

The resulting block is simple, connected and bridgeless. Removing one cycle edge leaves its cycle connected. For a tree edge, both of its shores in that copy contain a leaf. Use the two distinct leaf cycles to reach another copy and go between the corresponding leaves there, bypassing the edge. Each added root-pair edge joins vertices already connected through the leaf cycles. Adding a pendant at the designated root therefore gives a six-colorable graph. The hard coloring on its original recursive subtree still cannot be extended by a radius-r repair. Reaching another copy from the designated root first requires reaching a leaf beyond radius r.

To raise the girth, vary only the cyclic orders within the leaf cycles. The tree copies with the root-pair matching form a forest. Consequently every shortest cycle of length h<g contains a leaf-cycle edge uv. Pick another edge wz on that same leaf cycle with both ends at distance greater than g from u,v in the current graph. Such a choice exists for d sufficiently large depending only on g, since the graph has maximum degree three. Delete uv,wz and reconnect the two paths of the leaf cycle crosswise so it remains a single cycle, with each new edge running between the two distant endpoint sets. A new cycle using just one new edge must use a long old path. One using both either has a long old path between those sets, or uses old paths between u,v and between w,z. Each such local path has length at least h−1 since its endpoints previously formed an edge. Thus every new cycle has length greater than h. This strictly decreases the number of shortest cycles without creating shorter ones. Iterating yields girth at least g. The coloring rule on each modified leaf cycle and the bridge argument remain applicable. For fixed g the number of tree copies is constant, preserving O_g(2ʳ) order.

Finally join two copies of the block by one bridge between their designated roots. Using the second coloring in both and color 5 on the bridge gives a star coloring by the same root check. Conversely any coloring extending prescribed shore colors to the full graph restricts on either shore plus a pendant copy of the bridge to a valid pendant extension. Each originally hard shore must incur the edit lower bound.

## Checks and scope

Run the following in this directory.

```sh
python3 recursive_ports.py
python3 synchronized_padding.py
python3 pendant_radius.py
lean RecursivePorts.lean
```

The recursive replay constructs the baseline trees, enumerates the first two editable depths directly and checks the two recurrences. The separate 42-edge control requires exactly radius three and two old-edge changes, and includes an explicit bridgeless 503-vertex completion. Lean 4.33.1 verifies the color permutations, both finite merge rules and the symbolic obstruction at **every** depth in its kernel, without placeholders or native evaluation. The correspondence with tree colorings, synchronization, minimum-edit argument and arbitrary-girth block construction have written proofs. Independent Codex review checked the recurrences, the support argument and the completion mechanisms.

Nazeeh Abdul-Hadi specified the multigraph conjecture, evidence requirements and publication conditions. OpenAI Codex developed the boundary obstruction, proofs and reproducible checks. No claim of publication priority is made. The existence of six colors for all loopless subcubic multigraphs remains open.
