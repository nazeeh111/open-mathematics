# Six colors in every forward branch of a four-colorable graph

For every prescribed girth there is a finite connected simple cubic graph
with a specified star six-edge-coloring in which **every directed forward
neighborhood of depth three contains all six colors**. The graph also admits
a star four-edge-coloring. If it has M edges, the exact minimum numbers of old
edge colors that must change to obtain a star coloring with at most five or
four colors are M/6 and M/3 respectively.

Start with the cube on integers 0 through 7, adjacent when their binary
representations differ in one bit. Enumerate edges by increasing smaller
endpoint, then by increasing flipped bit mask (1,2,4). The three colorings
in this order are

| Palette | Edge colors |
|---|---|
| Six | 4 5 2 2 5 3 0 1 1 3 0 4 |
| Five | 4 1 2 2 3 3 0 1 1 3 0 4 |
| Four | 0 1 2 2 3 3 0 1 1 3 0 2 |

Given a directed edge entering u, take all nonbacktracking continuations
by three further edges, excluding the entering edge from the color count.
For every one of the 24 directions the union of the colors in these
continuations is the full palette. The [Lean certificate](DenseCube.lean)
enumerates these walks. It checks properness and excludes alternation
on every nonbacktracking four-edge walk for all three words. It also
checks the six class sizes and both Hamming distances. Run
`lean DenseCube.lean` with Lean 4.33.1; kernel reduction succeeds and the
axiom report contains only propext. An independent Codex review checked
the words by enumerating two-color components.

Pull the words back to a connected finite d-sheeted cube cover. Local
bijectivity preserves properness and nonbacktracking walks, and every
continuation in the base lifts, giving the same six colors at every site.
Each original name colors 2d of the 12d edges upstairs. Any coloring with
at most five names must omit at least one entire original name, even if
other names are freely renamed. With at most four names it must omit two.
The second and third words attain both lower bounds after lifting. To
obtain arbitrarily large girth, iterate the [binary edge-label cover
construction](contraction-covers.md): each closed walk lifting closed has
even multiplicity on every traversed edge. The support of the projection
of a cycle contains a cycle, since a nonbacktracking closed walk cannot
lie in a tree. Thus each iteration at least doubles the girth.

Depth three is optimal for simultaneous saturation in all directions.
At a cubic vertex, entering through any one neighbor leaves two other
neighbors as forward choices. The colors through depth two are contained
in the union of the palettes at those two neighbors. Six colors for every
entry would require the three neighboring palettes to be pairwise disjoint
triples inside a six-element set, which is impossible.

**Implication for vertex deletion.** In a cover of girth greater than
2t+9, delete any vertex v. Every terminal at depth t≥1 in its original
rooted ball has all six colors in its first three descendant levels.
Those descendant edge sets are disjoint across the 3·2^(t−1) terminals.
Consequently, creating a local vacancy simultaneously at all terminals
of that spherical cut requires changing at least 3·2^(t−1) exterior
edges, even if changes anywhere else are free. Yet the prescribed
six-coloring of G−v extends across v with zero old-edge changes by
restoring its original spokes. Thus the dense path required in the
[independent-vacancy reduction](independent-vacancies.md) can occur
in every direction even in an extendible coloring. Density alone cannot
certify a counterexample.

The general multigraph question remains open. Nazeeh Abdul-Hadi specified
the conjecture and certification criteria. OpenAI Codex found the three
words, developed the covering argument, and performed the independent
and kernel checks. The cover and arbitrary-girth deductions are written
proofs.
