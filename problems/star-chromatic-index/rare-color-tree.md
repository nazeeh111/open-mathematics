# A rare color in a vertex deletion at large girth

Let G be a finite simple subcubic graph, let v be cubic, and prescribe a star
six-edge-coloring of H = G−v. Suppose some color σ occurs on at most m old
edges, where m ≥ 1. **If the girth of G is at least 12m+16, then G has a
star six-edge-coloring.** In particular girth 28 suffices for a singleton
color. Forests have infinite girth here. Old edges may be recolored.
The absence of a short cycle is required only for the separation estimates
below. This is a conditional result for simple graphs.

## Gluing a forest using a local vacancy

Let T be a set of vertices inducing a forest. Every outside vertex incident
to T is called a terminal. Assume each terminal has just one edge to T and
any two terminals have distance at least 22 in G−T. Write S(x) for the old
edges at terminal x in G−T and Nⱼ(S) for edges at line-graph distance at
most j from S, also in G−T. Suppose G−T has a prescribed star six-coloring
and some σ is absent from N₁₁(S(x)) at each terminal. Occurrences of σ farther
away are permitted. Then the forest and every cut edge can be restored.

Add each cut edge to the forest as a leaf edge. This is still a forest
because the outside endpoints are distinct. Give it a strong five-coloring:
at each root color its incident edges distinctly, then choose the colors of
the child edges at each subsequent vertex to avoid all colors at its parent.
At most three colors are forbidden and at most two child edges need colors.
Distinct edges at line distance at most two now have distinct colors.
At each outside terminal x prescribe the color p of its cut edge and forbid
on S(x) the colors F of all other edges at the interior end of that edge.
We have p outside F and |F| ≤ 2.

Use the [five-transfer prescription](separated-attachments.md) separately at
each x. We recall explicitly why a *local* vacancy suffices. The state is
the vacant name and the set of at most two labels on S(x). A whole-class
transfer into the vacancy exchanges the two names. A sequence of at most
five such exchanges ends with p vacant and all labels of S(x) outside F.
This finite bound is proved in [SpareTransfers.lean](SpareTransfers.lean)
for two labels. Smaller sets can be padded, and the same computation or
projection applies. For L exchanges use successively the radii
1+2(L−1), 1+2(L−2), …, 1 about S(x). At the first step the target is
vacant through radius 11, two farther than the possible support radius 9.
At every following step, within two of its support, colors agree with
the previous full renaming of the *local initial* coloring. Its target is
therefore absent. Each local transfer preserves the star condition:
an alternating window involving a moved edge would repeat its target color
within two steps, so both occurrences moved and their prior color gives
the same prohibited window in the old coloring. Properness follows in the
same way. The edge stars of distinct terminals have line distance at least
21, leaving at least three between their radius-nine supports. In
particular the support of another terminal does not touch the radius-11
initial guard. On completion p is absent on N₁(S(x)) and the outside
flanks avoid F.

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
disjoint from T has an endpoint at distance at most 12 from T in G, add
a shortest path from T to such an endpoint. Each added path attaches at
just one existing vertex. It absorbs at least one further σ-edge by
including its endpoint. After at most m−1 additions the tree of selected
paths has at most D = 4+12(m−1) edges. Girth at least D+24 ensures it is
induced: a chord would close a cycle of length at most D+1. Two cut edges
at the same exterior vertex would close a cycle of length at most D+2.
Any exterior path between distinct cut terminals closes a cycle via the
tree using at most D+2 further edges. Hence exterior terminal distances
are at least 22. These arguments also apply to the initial tree alone.

At termination σ is absent on every exterior N₁₁(S(x)): an edge in this
neighborhood has an endpoint at exterior distance at most 11 from x, and
x is adjacent to T. Every edge outside T carries its old color because
v lies inside T. Apply the gluing result. This proves the assertion.

**Spatial consequence.** If G is a minimum-order counterexample to the
six-color conjecture, H has a star six-coloring by minimality. Fix any such
coloring, any σ and m ≥ 1 with 12m+16 at most the girth. At least m+1
distinct σ-edges have an endpoint within distance 4+12m of v in G. Indeed,
the first absorption must be possible, and after absorbing the first j
edges, 1 ≤ j ≤ m, the tree of selected paths still has at most
4+12(j−1) edges. If no next absorption were possible, the same cut argument
would give the forbidden extension. If one step swallows multiple edges,
count all such edges, which already have an endpoint in the current tree.
In particular every color in every such H-coloring has global multiplicity
at least 1+⌊(g−16)/12⌋ when the finite girth g is at least 28.

## Reproduction and verification scope

Run `python3 rare_color_tree.py` in this directory. The [constructor](rare_color_tree.py)
returns colors in the original edge order and checks every incident pair,
simple four-edge path and four-cycle in the final graph. The main example
uses three length-36 paths between the same two vertices, giving girth 72.
One choice of the color-5 positions exercises both diameter increments of
12 after the initial distance four. Other fixtures check a singleton, a
vacant color and the case in which all color-5 edges are far away. A separate
disconnected forest gluing fixture is checked by direct four-edge subsets,
including a deliberate invalid input with an occupied local vacancy.
Lean covers the local transfer lemma and the finite schedule bound cited
above. The tree-growth, distance and gluing arguments are written proofs.
The general conjecture remains open.
