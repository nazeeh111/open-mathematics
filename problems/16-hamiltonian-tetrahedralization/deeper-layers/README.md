# Hamiltonian tetrahedralizations with an independent third layer

[Paper](../deeper-layers.pdf) · [LaTeX](../deeper-layers.tex) · [arXiv source](../deeper-layers-arxiv.tar.gz) · [Independent verification](VERIFICATION.md)

Choose a vertex $p$ and color its neighbors green, the vertices two steps away red and those three steps away blue. Theorem 1.1 says that a simplicial convex three-polytope has a vertex-only Hamiltonian tetrahedralization if these are all its vertices besides $p$ and no two blue vertices are adjacent. This puts no upper bound on the degrees or on the number of blue vertices.

Theorem 1.2 permits polygonal facets for insertion. If no two blue vertices share a facet, a strict stack on a triangular facet through $p$ admits a cycle and also a passage between any two specified new facets. The two requests can use different meshes. For unmarked nonsimplicial inputs see the additional apex condition in Corollary 8.3.

## Finding the proof

- Figure 1 shows independent sites behind a red cycle. Each blue site has its own wheel of triangles.
- Figure 4 numbers the four- and five-sided interfaces. One pair in a profile means one path. Two pairs mean two paths with the stated ends. All cells must be covered.
- Figure 6 shows the three rows of contacts around a blue site. Their possible connections can be recorded even when the number of spokes is unbounded.
- Figure 8 explains why geometric alternatives are tested together. The unavailable requests have to fit the same projection.
- Figure 9 shows why leaving the annulus unchanged can lose a required passage. The example concerns the extra four-port requirement. It does not contradict TOPP 29.
- Figure 10 gives nested quadrilateral insertions and examples of unbounded diameter.

## Replaying the calculations

Use Python 3.10 or newer in this directory, without optimization. The programs need no third-party packages or input files.

```sh
python3 -B profiles.py
python3 -B independent.py
python3 -B icosahedron.py
```

The two finite checks use different implementations. [profiles.py](profiles.py) traces paths directly, branches on edge directions and checks that a state with the same counters never repeats on a branch. [independent.py](independent.py) contracts connected components, propagates local orientation patterns, and counts the words in a directed acyclic graph. The orientation test counts charged boundary **sites**. Two incoming sides at one boundary site use one of the two available sites.

| Calculation | Result |
|---|---:|
| Sufficient five-port records | 17 |
| Positive-width four-port closures | 50 |
| Red triangle productions | 866 |
| Full quadrilateral substitutions | 44,216 |
| Reachable six-port states | 1,150 |
| States requiring a stronger certificate | 54 |
| States from which one of these can be reached | 95 |
| Open bands at a deleted apex | 20,374 |
| Reduced vertices with run counters | 220 |
| Representative words | 290 |
| Longest representative in stations | 16 |
| Representatives containing a protected triple | 85 |

Of the 290 representatives, 19 use the full quadrilateral, 266 pass the individual orientation tests and five require the joint test. The reduction of long repetitions and its effect on all unchanged interfaces are proved in the paper. No bound on the size of the input polytope enters the finite checks.

[icosahedron.py](icosahedron.py) uses the exact homogeneous coordinates in Proposition 9.1. It tests hull supports, general position, and the signed boundary of the inner disk. It finds four candidate coverings, independently recovers them by strict circuit moves, and tests the actual cell adjacencies for each. Together they supply seven of the eight required four-port matchings. The missing 01 passage is obtained by one flip using bases 235 and 238.

## Lean 4 scope

With Lean 4.19.0 and its standard library run

```sh
lean --trust=0 -j1 -s 40000 -DwarningAsError=true DeeperLayers.lean
lean --trust=0 -j1 -s 40000 -DwarningAsError=true Protected.lean
```

[DeeperLayers.lean](DeeperLayers.lean) checks the finite four- and five-port transitions and the triangular induction, including the 866 implications and the marked, green and red terminal rules. [Protected.lean](Protected.lean) proves the matching identities used to expand the protected triples to arbitrary lengths. The files print their axiom reports. No problem-specific axiom or unfinished proof is used. The six-port state search, geometric repair tests, open band calculation and general quadrilateral substitutions remain Python checks. The geometry and the correspondence with an actual triangulated sphere are mathematical proofs in the paper. [VERIFICATION.md](VERIFICATION.md) describes the formal model and independent replay.

## Scope and credit

An edge in the third layer can invalidate the decomposition in Figure 6. The proof gives no claim for an arbitrary deeper component without the stated interface hypotheses. [TOPP 29](https://topp.openproblem.net/p29) remains open in general.

Nazeeh Abdul-Hadi developed the research framework, selected and directed the problem, and set the requirements for exact geometry and independent checking. OpenAI Codex developed the arguments, examples, programs, formal proofs, illustrations and manuscript.
