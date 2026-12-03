# A rare color in a vertex deletion at large girth

Let G be a finite simple subcubic graph, let v be cubic, and prescribe a star
six-edge-coloring of H = G−v. Suppose some color σ occurs on at most m old
edges, where m ≥ 1. **If the girth of G is at least 8m+12, then G has a
star six-edge-coloring.** In particular girth 20 suffices for a singleton
color. Forests have infinite girth here. Old edges may be recolored.
The absence of a short cycle is required only for the separation estimates
below. This is a conditional result for simple graphs.

## Gluing a forest using a local vacancy

Let T be a set of vertices inducing a forest. Every outside vertex incident
to T is called a terminal. Assume each terminal has just one edge to T and
any two terminals have distance at least 14 in G−T. Write S(x) for the old
edges at terminal x in G−T and Nⱼ(S) for edges at line-graph distance at
most j from S, also in G−T. Suppose G−T has a prescribed star six-coloring
and some σ is absent from N₇(S(x)) at each terminal. Occurrences of σ farther
away are permitted. Then the forest and every cut edge can be restored.

Add each cut edge to the forest as a leaf edge. This is still a forest
because the outside endpoints are distinct. Strongly color this forest in six colors as follows. At each outside
terminal record its exterior flank set A. For each cut leaf with assigned
spoke p let F be the other colors at its inside parent. We require a
schedule of at most three whole-class transfers starting with vacancy σ
and flanks A and ending with vacancy p and flanks avoiding F.

Root every component inside T. At a nonroot its incoming edge has color
c in the preceding parent's palette Q. Give its children distinct colors
outside Q. A cut child tests its own schedule against the other incident
colors at the current vertex. Every such assignment problem is feasible:
normalize σ to 5, pad Q to size three, pad the number of children to two
(three at a root), and enlarge each A to two nonblank names. Unconstrained
children may be given any fictitious restriction. The checker tries every
ordered assignment, computing shortest schedules by the existing finite
breadth-first search. It succeeds on all 1,000 root cases and all 6,000
nonroot cases (20 parent palettes, 3 incoming choices and 10² flank
decorations). Removing padding only relaxes restrictions. Each child
decision extends the already chosen colors, so induction finishes the
forest. [Finite assignment proof](forest_transfers.py)

Realize each schedule on the consecutive line-graph radii 5,3,1 for
three moves, or the corresponding suffix for fewer moves. Initially its
vacancy is absent through radius seven. Within two of each subsequent
support the coloring agrees with the previous full renaming. Therefore
each transfer preserves properness and the star condition by the
[local transfer lemma](separated-attachments.md). Terminal stars have
line distance at least 13, so radius-five supports at different sites
are separated by at least three and miss one another's radius-seven
guards. Finally the cut color is absent through the first two exterior
edge levels and the exterior flanks avoid F.

Now join the cut edges. An alternating window with a cut edge internally
would require equal flanks on either side, excluded by F. An end cut edge
next to exterior edges cannot repeat its color two positions later.
A four-edge window lying on the forest with its cut-leaf edges is covered
by the strong coloring. This checks all simple paths and squares.

## Absorbing the rare edges

First suppose no σ-edge has an endpoint within four steps of v in G.
In H the three neighbors of v have pairwise distance at least six and σ
is absent on the first four edge levels at each. The [two-transfer
insertion](separated-attachments.md) works locally: the old flank pairs
use five names and some two have union of size at most three. At those
two sites choose distinct names outside their union and different from σ.
Transfer the copies of each chosen name on the first two edge levels at
its site into σ. Each target is vacant within two of the support. Distance
six separates the two supports by at least three line steps. Use the chosen
names on those two spokes, and σ at the remaining site. Each spoke color
is absent on the two old levels at its site, and there is no pair of
mutually repeated colors across two spokes. Thus no new window alternates.

Otherwise take a shortest path from v to an endpoint of a σ-edge at
distance at most four. Its vertices form the initial T. While some σ-edge
disjoint from T has an endpoint at distance at most 8 from T in G, add
a shortest path from T to such an endpoint. Each added path attaches at
just one existing vertex. It absorbs at least one further σ-edge by
including its endpoint. After at most m−1 additions the tree of selected
paths has at most D = 4+8(m−1) edges. Girth at least D+16 ensures it is
induced: a chord would close a cycle of length at most D+1. Two cut edges
at the same exterior vertex would close a cycle of length at most D+2.
Any exterior path between distinct cut terminals closes a cycle via the
tree using at most D+2 further edges. Hence exterior terminal distances
are at least 14. These arguments also apply to the initial tree alone.

At termination σ is absent on every exterior N₇(S(x)): an edge in this
neighborhood has an endpoint at exterior distance at most 7 from x, and
x is adjacent to T. Every edge outside T carries its old color because
v lies inside T. Apply the gluing result. This proves the assertion.

**Spatial consequence.** If G is a minimum-order counterexample to the
six-color conjecture, H has a star six-coloring by minimality. Fix any such
coloring, any σ and m ≥ 1 with 8m+12 at most the girth. At least m+1
distinct σ-edges have an endpoint within distance 4+8m of v in G. Indeed,
the first absorption must be possible, and after absorbing the first j
edges, 1 ≤ j ≤ m, the tree of selected paths still has at most
4+8(j−1) edges. If no next absorption were possible, the same cut argument
would give the forbidden extension. If one step swallows multiple edges,
count all such edges, which already have an endpoint in the current tree.
In particular every color in every such H-coloring has global multiplicity
at least 1+⌊(g−12)/8⌋ when the finite girth g is at least 20.

## Reproduction and verification scope

Run `python3 forest_transfers.py` and `python3 rare_color_tree.py` in this directory. The [constructor](rare_color_tree.py)
returns colors in the original edge order and checks every incident pair,
simple four-edge path and four-cycle in the final graph. The main example
uses three length-36 paths between the same two vertices, giving girth 72.
One choice of the color-5 positions exercises both diameter increments of
8 after the initial distance four. Other fixtures check a singleton, a
vacant color and the case in which all color-5 edges are far away. A separate
disconnected forest gluing fixture is checked by direct four-edge subsets,
including a deliberate invalid input with an occupied local vacancy.
Lean covers the local transfer lemma and [gluing of pendant halves](StarCutGluing.lean). The three-transfer assignment table has a Python replay. The tree-growth, distance and gluing arguments are written proofs.
The general conjecture remains open.

One obstruction explains the choice of six interior colors. With only
five interior names different from σ, reducing all schedules to three
requires each terminal's opposite flank pair to differ from its given
two-set A when that pair equals A and both names are occupied. With
F=A, both flank colors must move and the vacancy must end at p:
after moving both original flank classes, one of their names is vacant
and the other is still occupied outside the flanks. With only three
moves, moving the p-class into that vacancy can leave an old flank
class outside F only if both old flanks have already left F. After two
moves they cannot both have left F (the second move enters the name
vacated by the first). Equivalently the finite schedule search gives
length four in this case. On a full cubic tree with all leaves at depth
five and A identical everywhere, every strong five-coloring presents
A at some leaf. Child colors are the complement of the parent's
three-color palette, so their orders only permute isomorphic subtrees.
The [checker](forest_palette_bound.py) expands each root palette and
independently follows the corresponding walks on disjoint pairs of
five names. At depths one through five, respectively 7, 4, 4, 1, 0
of the ten root palettes avoid A at every leaf.

For the Lean graph gluing replay, from this folder run

```sh
build=$(mktemp -d)
lean -o "$build/PaletteIncidence.olean" PaletteIncidence.lean
LEAN_PATH="$build" lean StarCutGluing.lean
```

The axiom report for the gluing theorem lists propext and Quot.sound.
It verifies properness and the four-edge conditions across the actual
cut in the named-edge multigraph model, assuming valid pendant-colored
halves, agreement and disjoint opposite flanks. The construction of
these halves at girth 8m+12 remains a written proof.
