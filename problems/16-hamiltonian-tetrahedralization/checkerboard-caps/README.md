# The cost of retaining a bipyramid

[Preprint](../checkerboard-caps.pdf) · [LaTeX](../checkerboard-caps.tex) · [arXiv source](../checkerboard-caps-arxiv.tar.gz)

A cap of five tetrahedra has three arms at one cell. Keeping all five forces a path to end in the cap. Figures 1 and 5 show two ways to pass through it instead. One changes two cells outside the bipyramid. The other uses one exterior cell and one cell inside.

For every integer $k\ge3$ the paper constructs examples with $5k+2$ vertices. Let $e$ and $h$ count discarded old cells outside and inside the bipyramid. For a cover by at most $q$ paths, where $1\le q\le k-1$, put $d=k-1-q$.

| Quantity minimized | Minimum |
| --- | --- |
| Exterior loss $e$ | $\max(0,k-2q)$ |
| Total loss $e+h$ | $2d$ |
| Strict flips from the initial mesh | $d$ |
| Exterior loss among meshes minimizing total loss | $d$ |

For a single path the minimum exterior loss rises from $k-2$ to $2(k-2)$ when the bipyramid must remain a union of cells. The lower bounds include meshes unreachable by the local constructions. Every example has a Hamiltonian mesh. The unrestricted question remains open.

## Exact examples

Run from this directory with Python 3.10 or later and the standard library. Keep assertions enabled.

```sh
python3 -B check.py
python3 -B local.py
```

[check.py](check.py) generates rational examples, scales to integer coordinates and checks supporting planes both before and after the two stages of insertions. The planar projection parameters are those in Proposition 3.1. For the finite tests, $m=3k-1$, the projection of the pole segment is $1/(100m^4)$ times the mean of the rim points, the height parameter is $1/(1600m^4)$ and the last displacement parameter is $1/64$. In general position the program adds small seeded integer offsets after a further uniform scaling, checks every four-point determinant and verifies the new hull directly. In the second family the quadrilateral facets are tested for exact coplanarity, support and crossing diagonals. No perturbation is used there.

For all $3^{k-2}$ ladder choices the program checks each prescribed flip by the five determinant signs, checks that the replacement has the same volume, reconstructs the entire mesh boundary and verifies that the owners of every interior triangle are on opposite sides. It checks each visit, path count and loss against the actual cell sets. It also checks the axial construction for every path bound. Distinct axial path bounds can reuse one mesh.

| $k$ | Vertices | Distinct meshes tested per family | Covers tested per family |
| ---: | ---: | ---: | ---: |
| 3 | 17 | 5 | 5 |
| 4 | 22 | 11 | 12 |
| 6 | 32 | 84 | 86 |
| 8 | 42 | 733 | 736 |

To select sizes, run for example `python3 -B check.py 4 6`. The default checks cover 1,666 meshes and 1,678 path covers across the two families. The fixed numerical parameters serve the examples. The existence proof chooses sufficiently small rational parameters for arbitrary $k$.

## Local checks

[local.py](local.py) independently reconstructs three small graph arguments.

- In a middle block the digits 0, 1, 2 denote the upper row and 3, 4, 5 the lower row. Subsets of all possible links verify the bound on ends with all cells present and the forced uses at the cut for the three deletion patterns in Lemma 4.3. Fourteen patterns remain after a loss when local degrees alone are tested.
- The six faces of a strict flip give 499 subsets with a partial pairing on the subset. Direct optimization of acyclic degree-at-most-two subgraphs on both duals gives a difference of at most one. An unmatched exterior contact represents one path ending outside.
- For every polygon triangulation on four to eight corners, both checkerboard words, all choices of the flipped lateral face and the three choices on its exterior cell, the program enumerates every set of internal links. The 8,802 tests verify uniqueness, the number of selected bases and exactly which marked sides are joined. The geometric crossing is a hypothesis in this calculation.

The programs are finite checks of written proofs. They do not enumerate arbitrary fillings or prove the general existence claim. These files contain no Lean formalization.

Nazeeh Abdul-Hadi directed the research, including the focus on exact geometry and marked contacts. OpenAI Codex developed the arguments, initial examples, checks and draft.
