# Exactly two graphs at the minimum order require six slopes

Every connected twelve-vertex simple graph of maximum degree at most four admits a proper straight-line drawing from the same five directions {∞,0,1,2,3}. Combining this result with the [disconnected classification](minimal-components.md), the only two twelve-vertex graphs requiring more than five slopes are K₅ disjoint from K₃,₄ with either one extra edge or two independent extra edges on its four-vertex side. Both have slope number six. The first is the unique edge-minimal example at the minimum order. Any **connected** graph of maximum degree four requiring six or more slopes has at least thirteen vertices.

## Enumeration

Complete the connected input to a maximal graph under the degree bound. The [order-eleven reduction](eleven-vertices.md) works at order twelve with the following predecessors.

- For a quartic graph with an edge having two or three common neighbors, contract the edge and replace parallel edges by single edges. The eleven-vertex predecessor is connected, has minimum degree at least three, and its maximal completion adds at most two edges. Only the quartic and two-adjacent-degree-three maximal profiles are needed. Undo the completion, check the degree pattern, and expand the contracted vertex in every permitted way.
- In the remaining quartic case, split a vertex by joining its four neighbors in two disjoint nonedge pairs. Its neighborhood has maximum degree one, so such pairs exist. The eleven-vertex quartic predecessor is connected or splits into components of orders five and six. In the latter case it consists of K₅ and the octahedral graph (the only six-vertex quartic graph, since its complement is a perfect matching). The reverse operation is tested on both types of predecessor. Removing isomorphic outputs gives 1,544 connected quartic cases.
- For a maximal graph with two adjacent degree-three vertices, contract this pair. The number of common neighbors is zero, one or two. The merged vertex can have degree two, so include **all** maximal eleven-vertex completions. For the other deficient profiles, apply the leaf, subdivision, triangle-ear and pendant-triangle reversals in the order-eleven proof. The pendant triangle uses a ten-vertex predecessor of sole degree two. Those ten-vertex graphs are regenerated using the same low-degree operations on orders nine and eight.

These cases exhaust all connected maximal graphs because the deficient vertices form a clique and the total deficiency is even. The deficient catalogue includes 19,663 constructions with repetitions. Deleting the edges added at the completion step preserves each drawing.

## Exact verification

Run these commands from the problem folder with assertions enabled. The Lean command requires Lean 4.19.0 on PATH.

```sh
python3 palette/twelve_quartic.py
python3 palette/twelve_deficient.py
python3 palette/eleven_lean.py --order 12
```

The two Python replays regenerate the graphs and check the integer-coordinate certificates for 21,207 placements. They require distinct points, the five allowed edge slopes, and no third vertex in any edge interior. Lean independently evaluates these coordinate conditions on the regenerated input using native evaluation. The proof that the enumeration covers all graphs uses the written reductions and the Python enumeration.

Nazeeh Abdul-Hadi selected the question, specified the drawing rules, and set the verification requirements. Codex derived and independently reviewed the predecessor argument and produced the certificates by integer lattice search. The bound for arbitrary graph orders remains open.
