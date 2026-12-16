# Vertex insertion in Hamiltonian tetrahedralizations

[Preprint](../fan-insertion.pdf) · [LaTeX](../fan-insertion.tex) · [Self-contained submission package](../fan-insertion-arxiv.tar.gz)

Let $P$ be the convex hull of a three-polytope $Q$ and a new exterior point $p$, with every old vertex still extreme. All meshes below use exactly the vertices of the corresponding solid. Adjacency means sharing a full triangle. A Hamiltonian mesh has a spanning path in this dual graph.

## Results and quantifiers

- **Arbitrary inserted degree.** If $Q$ has a mesh with at most one interior edge, $P$ has a Hamiltonian mesh. No traversal of the old mesh is required. If the old mesh has no interior edge, a Hamiltonian cycle on some mesh of $P$ exists exactly when two vertices share no facet. Polygonal facets are allowed in both hulls.
- **Cost at degree four.** Suppose the entire old dual is a path on $s$ tetrahedra. Minimize the number of old tetrahedra lost over every Hamiltonian mesh of $P$, with either end free. The maximum of this minimum is zero through $s=2$ and $\lfloor(s+1)/3\rfloor$ thereafter. The sharp worst-case flip distance from placing, in general position, is zero through $s=2$, one at $s=3,4$ and $\lfloor(s-2)/3\rfloor$ for $s\ge5$.
- **Admissible changes.** Section 2 characterizes all insertions for which each new tetrahedron contains $p$. One chooses an ideal of the old cells in the visibility relation, and triangulations of released parts of far facets. The characterization allows ties on interior faces and flat supporting facets. Section 4 specifies how to remember the two lateral contacts of each visit to an edge fan. Its parity criterion among all fillings requires the geometric restrictions in Lemma 4.1.
- **Exterior losses.** For every even $m\ge6$, both hulls in Theorem 1.3 have 4-connected graphs and rational vertices in general position. The old dual is Hamiltonian. The $m$ cells on the common edge of the two visible facets constitute the fan. Exactly $m+1$ insertions retain every other old cell. There are $(m^3+2m^2-2m+12)/4$ meshes losing at most one cell outside the fan, including the first $m+1$. No such mesh admits a Hamiltonian path, even with free ends and arbitrary reordering. Losing two exterior cells suffices while keeping all $m$ fan cells. The minimum total loss if every new cell must contain $p$ is five.

The last statement constrains changes to a specified starting mesh. Both complete hulls have explicit paths. [TOPP 29](https://topp.openproblem.net/p29) remains open in this investigation.

## Exact replay

Use Python 3.10 or newer with assertions enabled. From this directory run

```sh
python3 make.py
python3 audit.py
python3 ideals.py
python3 chains.py
```

[make.py](make.py) compares the generated witnesses for $m=6,8$ byte for byte with [fan6.json](fan6.json) and [fan8.json](fan8.json). A point is an integer row $(A,C,h,t)$ with positive $A+C+h-t$. Divide all four entries by this number for its affine representative. The rows of the old mesh, the two-cell repair and the conical repair are named by `old`, `repair`, `coned`. Their orders are `order`, `path`, `conepath`. The field `ideal` records the five old cells removed by the conical repair.

[audit.py](audit.py) imports no construction code. It computes supporting facets, checks the hull graphs by vertex deletion, determines visibility, and tests nonzero determinants, affine circuits, total volume, triangle incidences and all three spanning orders. It then searches over every four-element subset of the **whole** point set. For each choice of exterior cells to retain, any uncovered triangle that needs an owner must be supplied by one of the compatible candidates considered. Every completed mesh is checked, duplicates are identified by their cell sets, and a separate path search tests the full dual. This enumeration does not assume the word description in the proof.

| Fan length | Vertices of $P$ | Old path length | Two-cell repair | Conical repair | All exterior kept | Exactly one exterior lost | Hamiltonian in the last two classes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 20 | 31 | 34 | 36 | 7 | 65 | 0 |
| 8 | 24 | 39 | 42 | 44 | 9 | 150 | 0 |

[ideals.py](ideals.py) compares the ideal construction with a separate search over compatible positive-volume cell sets of full hull volume. On the cube $[0,6]^3$ all 74 old meshes are tested at each of four independent placements of $p$. The counts are 2,202, 3,126, 2,188 and 3,946 old-mesh and new-mesh pairs. The lists of actual pairs agree. Of the 296 inputs, 32 simultaneously have a flat facet and a tie on an internal triangle. This replay includes four-point circuits and changes of facet diagonals.

[chains.py](chains.py) constructs the path examples for every $1\le s\le14$, compares [chain5.json](chain5.json) and [chain14.json](chain14.json) with regenerated data, and checks the hulls, old path dual, new order and flip sequence. The enumeration uses the circuit routines from `audit.py` and allows any set of old cells to be lost below the claimed threshold. It prunes when already conflicting old cells reach the threshold. At $s=14$ there are 1, 1, 19, 87 and 633 meshes at losses zero through four. All 741 fail the dual path test. Four flips give a path at loss five.

## Lean 4 and scope

From the [Lean directory](../lean/) use the pinned toolchain and run

```sh
lean -j 1 -s 40000 FanLoss.lean
lean -j 1 -s 40000 FanTransfer.lean
```

[FanLoss](../lean/FanLoss.lean) proves the crossing obstruction for arbitrary traces on the four regions of Figure 2, the retained-column bound and the numerical optimization for $m\ge2$ with attainment at $s\ge5$. [FanTransfer](../lean/FanTransfer.lean) checks the signed boundary transfer table in the kernel, proves the reduction to one coefficient for closed traces, solves the count recurrence with arbitrary indices, and sums the three classes. The files print the axioms of the principal declarations. Neither file reads the JSON data. The construction of the geometric regions, the correspondence of words to fillings, the small numerical cases of Theorem 1.2, the Hamiltonian exclusions on the infinite family, and the general insertion and gluing arguments remain written proofs. The Python tests verify particular geometric inputs.

The archive contains the single self-contained `amsart` source, with its bibliography and figures. Extract it in an empty directory and run `pdflatex -halt-on-error fan-insertion.tex` three times.

Nazeeh Abdul-Hadi selected the unrestricted problem, specified the exact vertex and facet requirements, and directed the investigation toward insertion, endpoint data and independent verification. OpenAI Codex developed the proofs, examples, software, manuscript and Lean arguments. Fresh-context Codex reviews supplied internal checks of the arguments and computations. No external peer review or arXiv submission is claimed.
