# Opposite edges of hexagons

[Paper](../opposite.pdf) · [LaTeX](../opposite.tex) · [Self-contained source archive](../opposite-arxiv.tar.gz) · [Lean scope](../lean/README.md#opposite-edges-of-hexagons)

On vertex-disjoint hexagons of one face color in a cubic bipartite polyhedral graph, one can mark opposite edges in pairs. Deciding whether a Hamiltonian cycle uses at least one edge of every pair is NP-complete, even with an ordinary Hamiltonian cycle supplied. The reduction gives two turns at a designated forced edge and an explicit spanning-tree construction of the ordinary cycle.

The geometric decision problem retains the singleton tetrahedra and the boundaries between specified pieces. Each piece with four contacts allows two pairs. Each passage with two contacts must use one of those pairs. The article proves the exact correspondence with the graph problem for marked ends, then removes the endpoint prescription by a separate construction. Each output has a Hamiltonian path without the pairing requirement. **A negative answer here does not exclude a Hamiltonian mesh in TOPP 29.**

## Reproduce

Run from this directory with Python 3.10 or later and assertions enabled. Only the standard library is needed. These commands read and compare the distributed data. They do not replace it.

```sh
python3 -B piece.py
python3 -B forcing.py
python3 -B replace.py
python3 -B realize.py
python3 -B audit.py
python3 -B prism.py
```

- [piece.py](piece.py) checks the sphere, the split operation and the six path covers of an incidence. It enumerates Hamiltonian cycles by extending simple paths, obtaining 140 and 88 undirected cycles. All 30 cycles omitting the distinguished edge before splitting violate a pair. Both other turns have witnesses.
- [forcing.py](forcing.py) reconstructs [forced.json](forced.json), including the cut data and a refutation used by [Paired36.lean](../lean/Paired36.lean). The JSON reader supplies data to Lean. Its contents must pass the proved checker. The refutation uses 531 unit steps, 40 branches and 41 conflicts. Without connectivity there are 371 surviving degree-two assignments, so degree tests alone would give a wrong answer.
- [replace.py](replace.py) constructs the full reduction from the oriented face boundaries of the plane dual of the source. The default `replace(rims)` constructs ordinary cycles without searching for an A-trail. The executable also calls `replace(rims, search=True)` on two tests, enumerating the two transition choices at every old vertex. Only this test mode does exponential search in the source. There are 16 successful assignments for the octahedron, with 1,032 triangles before the splits and 1,224 after. The three-bundle multigraph has none, with 774 and 918 triangles respectively. The latter is a test of the construction outside the simple source class.
- [realize.py](realize.py) regenerates [positive.json](positive.json) and [negative.json](negative.json) exactly. These use the smaller three-path example of the paper, with two and three substitutions respectively. The positive case uses five single and three double passages.
- [audit.py](audit.py) independently enumerates binary induced-tree partitions, reconstructs the three-path base and substitutions, and checks the supports, turns, cell sets, signed face incidences, owner orders and contact pairings. It imports no construction or search code. Among the 20 base cycles, two use no middle edge and 18 use two. A cycle using all three is also excluded by the direct argument in the paper.
- [prism.py](prism.py) tests the free-end splices for both variants at $k=3,4,5$. It reproduces [prism.json](prism.json) and checks the cone order, support and incidence on a 222-vertex example with alternating strict and flat pieces. Here every Hamiltonian path preserving the decomposition violates at least one pairing, for any endpoints.

| Vertices | Four-contact pieces | Quadrilateral facets | Ordinary cells | Cells with paired visits |
|---:|---:|---:|---:|:---|
| 54 | 8 | 0 | 101 | 106 |
| 54 | 8 | 8 | 101 | 101 |
| 75 | 12 | 0 | 143 | infeasible |
| 75 | 12 | 12 | 143 | infeasible |
| 222 | 36 | 18 | 437 | infeasible even with free ends |

## Certificate conventions

Labels start at zero. In the geometric files, `K` and `T` are lists of triangles before and after splitting. The triangles of `K` retain their indices in `T` with the indicated substitution of a site. Each row of `marks` lists a center $x$ followed by four consecutive neighbors $a,u,v,b$. The new center replaces $x$ along those three triangles. The two added triangles $xx'a,xx'b$ follow the old list, in mark order. The two original contacts over $xa,x'a$ form one pair and those over $xb,x'b$ form the other.

The orders `plain` and `outer` start at `root` in the two sphere duals. The optional `routed` order meets the constraints on `K`. The virtual root is deleted for the actual mesh. A vertex row $[x,y,z,w]$ means $(x/w,y/w,z/w)$ with $w>0$. The last row is the apex. Lists `direct` and `constrained` give tetrahedra in order, each as four labels. In `models`, `flat` is a common flag or a list in mark order. Weights are `scale` except on split edges, which have weight zero or one according to that flag. The resulting integer support and incidence calculations do not require rounding.

The 36-node graph was found in a search of Eulerian sphere triangulations generated with [plantri](https://users.cecs.anu.edu.au/~bdm/plantri/). No census or minimality is asserted. A reader can check the result from the triangle table alone. The general reductions, their complexity bounds and the lifting proofs are mathematical arguments. The programs check the stated data and cases. Independent readers also tested the examples by perfect matching enumeration, exact intersections and separate lift calculations during preparation. This was an internal audit, not peer review.
