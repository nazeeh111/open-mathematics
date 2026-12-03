# Degree-four graphs and the number of slopes

[Twelve vertices are necessary and sufficient to force six slopes](eleven-vertices.md). [Fixed-palette path extensions](long-paths.md). [Both minimum-order obstructions](twelve-vertices.md). [Graphs without admissible quartic splits](splitting.md). [A common palette for iterated vertex truncations](iterated-truncations.md). [Reduction to K₄-free graphs](clique-free.md). [Quartic completion and sparse inputs](regular-completion.md). [Reduction to 4-edge-connected quartic components](four-edge-connected.md). [Simultaneous K₄-free and 4-edge-connected reduction](combined-reduction.md). [Fixed-position inverse splits](fixed-splits.md). [Linear vertex movement in general position](general-position-splits.md). [Terminal rigidity and its full range on 17 slopes](generic-terminals.md). [Sixteen slopes for terminal matchings of span at least four](permutation-redraw.md#sixteen-slopes-for-a-matching-with-consecutive-endpoints). [Product obstruction with a common 12-slope drawing](permutation-redraw.md#a-limit-on-the-cartesian-product-method). [Three- and four-port gluing](port-gluing.md). [Five slopes for all 31 triangle-free quartics of order thirteen](thirteen-triangle-free.md). [Crossing insertions and cutwidth](crossing-splits.md). Every graph through eleven vertices admits five.

**Partial result, 2 December 2026.** There is a twelve-vertex simple 4-regular graph with slope number exactly six. Consequently any absolute bound in entry 17 must be at least six. The existence of such a bound remains open in this investigation.

## Adding a matching to a subcubic drawing

For connected inputs, the existence of a universal bound is equivalent to the same question for **connected simple 4-regular graphs with a perfect matching**. Removing that matching leaves a cubic graph. The two directions of the equivalence use an explicit drawing construction across two-edge cuts and Tutte’s matching theorem. For arbitrary disconnected inputs a separate bound for unions of odd-order 4-edge-connected quartic components suffices together with a bound for the perfect-matching class. These two bounds are still missing. [Reduction and clearance proof](matching-reduction.md)

A [terminal-dimension bound](subcubic-terminals.md) shows that a subcubic frame can lock at most six unused incidences up to translation and scale, with equality attained by a triangular prism. Every [spaced permutation of the quartic chain](permutation-redraw.md) admits an ordinary drawing from one common palette of 14 directions.

A [connected twelve-vertex graph with two free incidences](five-palette-pin.md) forces the rational five-slope palette {∞,0,1,2,3} up to a linear change. This reduces the five-slope question for connected graphs with spare degree to testing a single palette.

At six slopes the [parameter criterion](palette-limits.md) reduces the full question at that threshold to one real palette or a one-sided limit at an algebraic direction. A [prescribed-direction family](palette-transfer.md) requires parameters of unbounded algebraic degree, although the same ordinary graphs for even powers of two all admit one rational five-slope palette.

The [union of K₄,₄ and the five-crown](bipartite-palettes.md) is bipartite, 4-regular and has slope number exactly five, although each component has slope number four. The proof classifies the optimal palettes of balanced complete bipartite graphs and gives an independently replayable harmonic-palette exclusion.

There is a positive case on the original vertices: **14 fixed slopes suffice** if deleting a matching leaves components of size at most four. The matching can connect the components arbitrarily. For a clique expansion of a 4-edge-connected quartic multigraph the construction uses only eight slopes. [Circulation construction and exact drawings](clique-matching.md)

A [flexible frame with rigid terminals](rigid-terminals.md) shows why extending an already labeled drawing is a stronger requirement. One fixed finite set of prescribed frame directions can force arbitrarily many extra matching directions. The reversing examples admit a bounded palette when all edges may be redrawn.

## High-girth expanding covers with exactly four slopes

Every fixed finite list of connected 4-regular graphs has **common Cayley covers** of unbounded order and logarithmic girth. The covers form an expander family and each accepts **any four prescribed directions**. The expansion lower bound can depend on the list. The proof combines binary parity covers with four-reflection congruence graphs and checks that the combined drawing preserves the covering projections. Thus expansion and increasing girth together cannot force a fifth slope. [Theorem, references and exact constructions](four-slope-covers.md)

The quotient still matters: a four-slope cover can project onto a graph requiring five or six slopes. For certain integer weights, selecting one point per fiber in the parity drawing of a connected 4-regular base on n vertices requires at least n+1 different directions among the resulting base edges. Uniform averaging can instead collapse every base vertex to a point. [Why transferring the drawing fails](cover-descent.md)

## Reducing the unrestricted question

Fix any treewidth threshold T and growth exponent R ≥ 2. Boundedness for the whole class is equivalent to boundedness for **unions of 4-regular components that each exceed both thresholds**: each has treewidth greater than T and contains a radius-r ball larger than rᴿ for some integer r ≥ 2. A strong-grid embedding theorem of Krauthgamer and Lee and a fixed algebraic projection give one palette for every discarded slow-growing component. [Growth theorem and reduction](growth.md)

For an expander family there is a further obstruction: a drawing algorithm using boundedly many slopes must use at least order log log n distinct length ratios between incident edges on n vertices, for fixed degree and expansion bounds. This holds even if the numerical slopes and ratios are chosen anew for every graph. A finite averaging proof gives an explicit order bound when both counts are prescribed. [Expander argument and limits of local rigidity](expander-ratios.md)

## Upper bounds and the six-direction case

Graphs of maximum degree four and treewidth at most k all admit drawings from **one fixed set of at most 14·[29(k+1)]² + 58(k+1) − 3 rational slopes**. Coordinates are explicit for every bag of a tree-partition. This rules out every bounded-treewidth family as an unboundedness witness, including the entire search class that produced the example below. [Construction, proof and replay](tree-partitions.md)

Every connected abelian Cayley graph of maximum degree four or less has a drawing with **at most 48 slopes** even when treewidth grows. For two commuting cycle permutations the construction uses rational character coordinates. Its palette may depend on the graph. [Character coordinates and rational projection](commuting-factors.md) A second construction gives **one fixed algebraic palette of at most 146,400 directions for arbitrary disjoint unions** of these graphs. [Common palette construction](common-abelian.md)

The twelve-vertex example draws with **every six-direction palette that can draw its complete component**. These palettes have just two forms up to linear change: the five pentagon directions plus one arbitrary direction, or a particular set of six rational slopes. A one-parameter drawing checks the whole pentagon case. [Classification and parameter test](six-directions.md)

## The graph

Let H consist of the complete bipartite graph between {0,1,5,6} and {2,3,4}, with the two additional edges 01 and 56. Take G to be the disjoint union of H and a complete graph on five vertices. Both components are 4-regular. It matters that a drawing of their union has one palette shared by both components.

In a drawing of the complete component no three vertices can be collinear. Otherwise the segment between the outer two contains the middle vertex. Each direction therefore covers at most two of its ten edges. If G uses at most five directions, the complete component uses all five. Jamison's equality theorem then makes its points an invertible affine image of a regular pentagon. Applying the inverse affine map to the entire drawing preserves crossings, distinctness, betweenness, and parallelism. This confines H to the five pentagon directions. [Jamison, *Few slopes without collinearity* (1986)](https://doi.org/10.1016/0012-365X(86)90012-9)

## Why H cannot use those five directions

Write f = (1+√5)/2. Use coordinates in which the direction vectors are

    (1,0), (0,1), (−1,f), (−f,f), (−f,1).

Indeed the map T(x,y) = (−y,x+fy) sends each listed vector to the next and the last to (−1,0). It is linearly conjugate over the reals to rotation by 36 degrees, up to the choice of orientation, since its eigenvalues are exp(±iπ/5). These are the five unoriented directions of an affine regular pentagon: the consecutive side vectors may be chosen as the even powers of T applied to (1,0), and the diagonals are sums of consecutive side vectors. The identity I+T²=fT puts those diagonals in the same palette. Powers of T permute the five directions transitively. A power of T, translation and a nonzero scalar dilation thus place vertex 0 at (0,0) and vertex 1 at (1,0).

Each of 2,3,4 completes a triangle on 01. Its position is the intersection of two nonhorizontal lines of different palette directions, one through each endpoint. This gives twelve points. Enumerate the unordered triples of distinct such points and retain those giving a valid drawing of the five vertices and their seven prescribed edges. There are 86 triples.

For each triple, a prospective vertex 5 must see all three points in palette directions. At most two can lie on one line through 5, since two on the same ray would place the nearer one on an edge to the farther one. Thus intersections of lines of distinct directions through pairs of the triple exhaust the possibilities, including cases with two opposite rays. Retain the positions individually valid with the five vertices already placed. Vertex 6 has the same choices before the final edge is imposed.

| Individually valid positions | Number of triples |
| ---: | ---: |
| 0 | 40 |
| 1 | 28 |
| 2 | 18 |

For each of the last eighteen triples, the only possible pair puts one endpoint on an edge from the other endpoint to the triple. This exhausts the normalized drawings.

The finite calculation uses the ring of pairs of integers representing a+b f, with f²=f+1. For lines through p,q in different directions d,e, their intersection is p+d det(q−p,e)/det(d,e). The ten direction determinants are units in this ring. Test a third point for collinearity by its determinant and for interior membership by comparing a nonconstant coordinate with both endpoints. All tests include both newly drawn edges and previously drawn edges. The [exhaustive search](palette/search.py) implements the labeled version of this argument.

## A drawing with six slopes

Adjoin direction (1,1) to the displayed five. In order 0 through 6 the following coordinates draw H:

    (0,0), (1,0), (f−1,f−2), (f−1,f−1),
    (−f,f), (−2,2f−1), (−1,2f−1).

Use the pentagon constructed above for the complete component. Translate its bounding box clear of that of H. Every edge stays in its own box. The exact coordinate checks and the obstruction together establish equality for G.

## Why the union matters

Each component by itself admits a drawing with at most five slopes. For H, put its four-vertex side in the even positions 0,2,4,6 of a regular octagon, and its three common neighbors in positions 1,3,5. Use the matching edges joining positions 0 to 2 and 4 to 6. A chord between indices i and j has direction π/2+(i+j)π/8 modulo π, by subtracting the two unit-circle coordinates. The bipartite edges use the four odd residues of i+j modulo eight. The matching edges both use residue two. No three vertices on the circle are collinear. Thus taking the larger of the two componentwise slope counts can underestimate the number needed for their union.

## Reproduction

From this folder, run the following with Python 3.9 or later, using its standard library.

```sh
python3 palette/search.py --witness
python3 palette/search.py --scan 7
python3 independent.py
python3 lift.py
python3 tree_palette.py
python3 abelian_drawing.py
python3 common_abelian.py
python3 frame_average.py
python3 palette/pentagon_extension.py
python3 palette/rational_six.py --witness
```

The first command checks the labeled tree, the unordered table, and the six-direction drawing including cross-component incidences. The second reproduces the search that found H. The [independent implementation](independent.py) uses a different affine chart and delays all segment-interior tests until the end. It enumerates 220 triples, obtains 1,528 direction-compatible placements and rejects every one on incidence. The fourth command checks the double-cover calculation. The remaining commands test the tree-partition and abelian constructions, the expander averaging identity, and both six-palette cases.

## Status, scope and credit

The dated literature recheck found the degree-three upper bound, the degree-five unboundedness construction, and an explicit statement that degree four remains open. The planar bounded-degree theorem applies only to planar inputs. Targeted searches for a later resolution, including 2024–2026 and arXiv, identified none. A separate search for six-slope lower bounds and the seven-vertex component found no priority evidence sufficient for a first-result claim. [Mukkamala and Pálvölgyi](https://domotorp.web.elte.hu/cikkek/slope_new_final.pdf) · [Pach and Pálvölgyi](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v13i1n1) · [Pilatte, introduction](https://jocg.org/index.php/jocg/article/download/3104/2840/8452) · [Keszegh, Pach and Pálvölgyi](https://doi.org/10.1137/100815001)

Nazeeh Abdul-Hadi selected the problem, specified the drawing conventions, and set the verification and publication criteria. OpenAI Codex agents developed the obstruction search, found and checked the coordinates, devised the tree-partition and commuting-generator constructions, and drafted the proofs and code. The continuation used Codex to develop the fixed-palette projection and lattice folding, and to prove the incident-ratio obstruction; the group averaging argument is an application of uniform amenability. Codex also developed the slope projection for parity and matrix covers and the synchronized cover proof. The covering theory, Apollonian Zariski-density theorem and expansion theorem are attributed to their sources in the proof. Codex developed the bipartite palette comparison and its coordinate checks, using the known balanced complete bipartite slope number. Codex derived the six-slope limit criterion, the determinant degree bound and the transfer construction, and produced the exact and Lean replays. Codex proved the connected five-palette pinning criterion, developed its exact enumerations and verified the integer witness. Codex derived the terminal-dimension bound and the 14-direction permutation redraw, independently reviewed their proofs, and wrote the exact drawing replay. Codex developed and independently checked the matching reduction, two-terminal assembly and circulation construction; the reduction uses the standard cactus decomposition and Tutte’s theorem. The treewidth application uses the cited tree-partition theorem of Distel, Kaul, Kaul and Wood. The classification of five-point equality cases is Jamison's. No claim of historical priority is made for the example.

The [independent checks](review.md) record the incidence case that changed the verification. The [research notes](routes.md) give the remaining mathematical gap and an ordered-field reformulation for further work. The [Lean verification record](lean/README.md) identifies the checked statements. The full boundedness question has no Lean proof here.
