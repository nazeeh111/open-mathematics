# What a five-coloring of the matching contraction must preserve

**Partial result, 2 December 2026.** For a simple cubic graph of girth at least five with a perfect matching, the contracted graph is simple of maximum degree four. Proper five-edge-colorability of the contraction follows from Vizing's theorem. Lifting those colors and assigning color six to the matching can still leave a bichromatic path entirely outside the matching.

We prove that every splitting of a single K₅ admits a suitable contraction coloring. Already on a specified two-sheet cover of K₅, every five-coloring pulled back from the base fails, although a coloring chosen on the two sheets succeeds. This distinction persists at arbitrarily large girth. Separately, every cubic loopless multigraph with a perfect matching has a cover of degree at most four admitting a single matching color and four complementary colors.

## Exact condition for a simple contraction

Write M for a perfect matching, F for the complementary cycle factor and H for the contraction of M, retaining edge identities of F. In the simple girth-five case a loop would give a parallel pair in the original. Two edges between the same contracted vertices would yield a triangle or a four-cycle. Thus H is simple and four-regular. At each contracted vertex its four incident edges come in two prescribed pairs, one for each original endpoint of the matching edge. Following a pair at each step traces exactly the F-cycles. Conversely, splitting each vertex of H according to its two pairs and joining the two parts by a matching edge recovers the original cubic graph.

With H simple, a proper five-edge-coloring of H yields a star coloring after lifting and giving M a fresh color **exactly when no four distinct consecutive edges following the prescribed pairs alternate between two colors**. Properness is immediate. A bichromatic window involving the fresh color must alternate and use two different F-edges separated by a matching edge. Those F-edges meet in H and have different colors. The other windows lie on individual F-cycles, where four distinct consecutive edges give a path or a four-cycle.

Conversely, if a star six-coloring uses the same color on every matching edge, then its restriction to F is proper on H. Consider two F-edges at opposite ends of the same matching edge. If their colors agree, extending their three-edge path by the matching edge at one free end gives a forbidden alternating window. Simplicity of H ensures that the two exterior edges have different far matched pairs, so the extension is simple. Thus the paired-trail condition characterizes this strategy exactly.

## Why one copy of K₅ works

Label the vertices 0 through 4. Fix a permutation p of these five residues. Give edge ij the color p(i)+p(j) modulo five. These colors are proper. For each vertex there are three pairings of its four incident edges, so there are 243 labeled choices of the local transitions. Every choice admits at least one permutation p for which the paired trails pass the exact condition. Here is an exhaustive finite proof. For each profile and each permutation, start with each of the 20 oriented edges, apply the paired successor three times, and discard traversals with a repeated edge. Accept this permutation if none of the remaining tests has both opposite pairs equal. This gives the following counts after identifying color permutations.

| Compatible colorings up to color permutation | 1 | 2 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Pairing profiles | 6 | 60 | 30 | 120 | 27 |

[Lean finite proof](FiveContraction.lean) verifies existence of a residue permutation for every profile. Separately, [the replay](contraction_five.py) checks the counts and completeness of the coloring family. Indeed a proper five-coloring of K₅ must use two edges of each color. Each color misses one vertex, and each vertex misses one color. For each possible missing vertex there are just three possible perfect matchings of the other four vertices. Retain the choices partitioning all ten edges and normalize their words in order of first occurrence. This yields the same six words as the residue construction.

## Joining compatible contractions across two edges

The positive class is closed under an edge sum. Take two disjoint simple four-regular contractions, each with its own prescribed pairs and compatible proper five-coloring. Remove one edge from each and join their exposed ends crosswise, preserving the four local pairings by replacing each removed incidence with its new incidence. The resulting transitioned contraction also has a compatible proper five-coloring. In particular this handles arbitrary iterated edge sums of K₅ blocks with any prescribed pairings: cutting and capping a two-edge join transfers the prescribed pairs back to the two smaller blocks.

To prove closure, permute the colors on the second block so that both removed edges have the same color s. On each side there are at most two colors on the immediate predecessor and successor of its deleted edge in its paired circuit. There are four colors other than s, so a further permutation fixing s can make the two sets disjoint. Give both new edges color s. Properness at each contracted vertex is preserved. In the split cubic graph, the two deleted complementary edges belonged to cycles of length at least three, since the contractions were simple. Their remaining paths form one cycle joined by the two color-s seams. A four-edge window containing exactly one seam internally has different flanking colors. A window ending at a seam has the same color sequence as a window at the corresponding old edge. If it uses three old edges on the same side, that side's old cycle has length at least four, so the old four-edge test applies. A window containing both seams has at least two other edges between them on either side, hence the seams must be first and fourth. Those positions have different colors in every proper bichromatic window. All other paired windows lie in the old blocks. The exact condition now gives the star six-coloring.

## Two sheets can require different choices

Use two K₅ layers. Keep base edges in their layer except edge 01. For that edge connect each layer's vertex 0 to the other layer's vertex 1. This is a connected two-sheet graph cover of K₅. Split its vertices with local codes 01210 and 02101 respectively, in vertex order 0 through 4. To decode at vertex v, write its four neighbors in increasing order as a,b,c,d. Code 0 chooses ab|cd, code 1 chooses ac|bd and code 2 chooses ad|bc, where ab means the two incident edges directed towards a and b.

In the resulting simple cubic graph G, number the 20 complementary edges by layer, in lexicographic base-edge order, taking the sheet at the smaller base endpoint. Number the ten matching edges after them, first by layer and then by base vertex. G is connected and has girth five. The following table gives a forbidden window for each normalized base coloring. Each cell in the right columns consists of two opposite edge IDs in that window. The two IDs in either cell take equal colors.

| Base word | Opposite edges | Other opposite edges |
| --- | --- | --- |
| 0123234401 | 0, 8 | 1, 9 |
| 0123241340 | 0, 19 | 1, 16 |
| 0123314420 | 0, 19 | 16, 17 |
| 0123342041 | 1, 9 | 5, 8 |
| 0123412304 | 2, 6 | 3, 7 |
| 0123431024 | 12, 18 | 13, 15 |

Nevertheless the layer words **0123431024** and **0123412304**, together with color 5 on every matching edge, give a star six-coloring. Each layer uses a different normalized word. The replay checks the displayed color assignment directly on the split graph and independently by enumerating the incident-edge and four-edge constraints. As another way to see why mixed choices work here, the two layer words agree at the switched edge, and the replay verifies all four-edge windows through either seam.

Two sheets are the smallest possible degree for failure of this fixed-base pullback, by the one-sheet theorem. The obstruction concerns the specified projection and matching.

## The same obstruction at every girth

A finite connected simple graph B of girth h with a cycle has a finite connected cover of girth exactly 2h. At each vertex place sheets indexed by bit vectors with one coordinate for each edge of B. Over edge e, join the sheets differing in coordinate e. Take any connected component, which still covers B by path lifting. A simple cycle upstairs projects to a closed walk with no immediate reversal, including at closure. To close in the covering, the walk must use each of its edges an even number of times. Its support contains a cycle, since a closed walk on a tree must reverse an edge immediately. The support has at least h edges, giving length at least 2h. Conversely, winding twice around a shortest cycle produces a simple lifted cycle of length 2h: the two visits above each base vertex have different bit vectors, and the second lap restores every coordinate. Finite covers of the cubic graph remain cubic and contain cycles. Iteration therefore reaches any specified finite girth.

Apply this construction to the 20-vertex G with its marked matching. Contracting lifted matching edges gives a cover of the marked contraction, since its four external incidences lift bijectively. The witnesses in the table lift to forbidden four-edge windows. A path lifts to a simple path. A square lifts for four steps to a path or a square. The positive coloring also lifts: each two-color component downstairs is a path of length at most three, and its preimage is a disjoint union of copies of that path. Here simplicity matters, since arbitrary covers of a parallel two-cycle can create longer bichromatic cycles. This proves the asserted persistence.

## A bounded cover with a positive coloring for every matching

For any finite loopless cubic multigraph with a perfect matching M, orient each complementary cycle F, including a two-cycle with its two distinct edges. Make four sheets indexed by residues modulo four. A directed F-edge goes from sheet t to sheet t+1 and gets color t. A matching edge joins sheet t to sheet t+2 and gets color 4. A connected component projects as a cover of each connected input under consideration.

At a vertex on sheet t, the F-colors are t−1 and t. At its matching neighbor they are t+1 and t+2. The sets are disjoint, excluding every forbidden mixed window. Consecutive F-edges have successive colors modulo four, so the F-windows also pass. This gives a star five-coloring even when the input had parallel edges. Equivalently the sheet labels map the cover locally bijectively to K₄, carrying F to its square and M to its diagonals. Four is a sharp degree bound **for this marked K₄-cover requirement**: if F contains an odd cycle of length l, all its lifted cycles must have length divisible by four in any cover respecting the marked square of K₄. Their total length is d·l in a d-sheet cover. Thus four divides d.

There is also a two-sheet construction if the matching may use two private colors. Crossing a complementary edge flips the sheet bit, and crossing a matching edge preserves it. Each lifted F-cycle is even, so it admits a three-color star word, including 01 for a parallel pair. Give each matching edge a color private to its sheet. Any mixed alternating window would contain two matching edges on opposite sheets, with different colors. This invokes the [even-cycle words and gluing argument](square-factor.md). Neither cover construction guarantees a coloring invariant under the sheets, which is what descent to the original graph would require.

## Reproduce and interpret

Run `python3 contraction_five.py` and `lean FiveContraction.lean` (Lean 4.19.0) in this directory. Independent review also checked the positive and negative 20-vertex certificates by traversing components for each color pair, and checked the finite cover constructions. Lean checks the finite paired-trail existence theorem, using compiled Boolean evaluation. The correspondence with split cubic graphs, the two-sheet obstruction, both general cover constructions and the girth argument are outside that formal theorem.

The [problem board](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) and the [2026 Halin graph paper](https://doi.org/10.3934/math.2026124) concern the exact open universal question. [Dvořák, Mohar and Šámal](https://arxiv.org/abs/1011.3376) give the seven-color bound. The present obstruction does not exclude suitable colorings of the contraction itself or changing the matching. No priority claim is made. Nazeeh Abdul-Hadi specified the conjecture, certificate and verification criteria. OpenAI Codex derived the constructions and performed the computational and independent checks.
