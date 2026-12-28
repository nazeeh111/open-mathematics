# Long strips on the boundary of a three-polytope

The [paper](../long-strips.pdf) proves a sufficient condition for a Hamiltonian cycle in the face-adjacency graph of a tetrahedralization on the given vertices. If the prescribed boundary uses the diagonal between the two fan vertices in a polygonal facet, the guarantee is a path. A separate construction adds vertices near one corner and changes the hull. TOPP 29 remains open in general.

## Run the checks

Use Node.js with BigInt and array indexing via `.at()`, and Python 3.10 or newer. These commands use only standard libraries and the files in this directory. They require no Git checkout or network access.

```sh
node strip.mjs --pairwise --hard
python3 -B replay.py
python3 -B intersections.py --test
```

- `strip.mjs` generates the exact examples. The default run covers the small inputs. The two flags add independent pairwise clipping on small inputs and six large constructions from the 84-vertex seed. For every run it checks the supporting planes, signed incidences, sum of determinant volumes, distinct positive-volume cells and shared triangles, including the closing contact of a cycle. Where a supporting plane contains four vertices, it checks that the two boundary triangles split the quadrilateral.
- `replay.py` requests integer certificates from the constructor and verifies them separately. It checks 17 small cases and the four large examples in Table 1. For the latter it recomputes all coordinates over the rationals, recovers the rows from the tetrahedra and checks the maximum row lengths and counts of repeated long fronts. Each certificate also has a negative control with a broken adjacency, or a repeated cell for the three-cell cycle.
- `intersections.py` clips every edge of either tetrahedron against the four closed half-spaces of the other. It tests each interval against the common endpoints of the edge, using integer cross multiplication. The test mode accepts a shared face and rejects an overlap, a crossing and an unlabelled contact. Large cases use the paper's positive-chain lemma for conformity.

A shorter replay and a single certificate can be obtained with

```sh
python3 -B replay.py --small
node strip.mjs --emit polygon-cycle
```

The JSON fields are `vertices`, `facets`, `cells_in_path_order` and `cycle`. The facets field gives the **triangulated** boundary, even on a polygonal face. All labels start at zero. Read the integer coordinates with an arbitrary-precision parser, such as Python's `json.load`. The emit command uses the first routing choice. To check one example with Python, replace `--small` with any name in `SMALL` or `LARGE` in `replay.py`.

## What to expect

The first command prints one summary per example. The integer `policies` counts the tested routing choices, which can give identical orders. The one-passage examples try eight choices and the small cycles from the sweep try both neighbor choices. The `pairs` list reports the pair counts for each different set of cells within an example. The run covers 26 small examples with 28 such sets and 43,918 unordered pair checks.

| Example | Vertices | Cells | What it tests |
| --- | ---: | ---: | --- |
| `one-edge` | 13 | 10 | The fronts are `adb`, `ab`, `acb`. The section at the fifth private vertex joins two paths of five cells each. |
| `minimum-cycle` | 11 | 15 | The same arc with seven private vertices, meeting the sufficient bound. |
| `one-edge-cycle` | 13 | 19 | A fan replaces the one-edge front. |
| `skew-left-cycle`, `skew-right-cycle` | 13 | 20 | Both orientations of the six-cell replacement. |
| `chain-flip-left-cycle`, `chain-flip-right-cycle` | 49 | 94 | A flip after two vertical pairs, including a repeated link. |
| `chain-polygon-cycle` | 50 | 97 | A flip at a facet diagonal with no preceding vertical pair to absorb. |
| `diagonal`, `diagonal-other-cycle` | 13 | 10, 18 | A path for the prescribed diagonal and a cycle for the other diagonal on the same hull. |
| `polygon-cycle` | 26 | 51, 50 | Both neighbor choices on a quadrilateral facet, with 1,275 and 1,225 pair checks. |
| `hard-triangle-cycle` | 737 | 3,242 | Maximum row 18 and 43 repetitions. |
| `hard-quadrangle-cycle` | 733 | 3,248 | Maximum row 18 and 44 repetitions. |
| `hard-local` | 247 | 1,812 | A traversal starting at the cap. |
| `hard-local-cycle` | 248 | 1,974 | A cycle after adding one further vertex. |

The small examples also include `tetra-flat`, `skew-flat`, `skew`, `polygon` and `mixed` with path and `-cycle` versions, the two section tests `chain` and `diagonal-chain`, and the cycles `chain-cycle`, `chain-skew-left-cycle`, `delayed-cycle` and `single-triangle-cycle`. The other two large examples, `hard-triangle` and `hard-quadrangle`, use a single passage through each intermediate row. The programs certify the particular orders directly. They do not enumerate the worst-case bound.

For both local meshes, identifying every new label with vertex zero and dropping repeated images gives the 153-cell pull at zero. In the inherited order of the path there are 57 missed contacts. The separate obstruction to **any** reordering is checked by a search on four completed 38-node graphs from the seed. Each search visits 32,968 prefixes. The `collapses` field also records comparisons of label lists at other corners. Those counts do not assert that arbitrary meshes can be collapsed to those corners.

## Data and typesetting

The file `seed84.json` is an unchanged copy of [the integer realization in Open Mathematics](https://github.com/nazeeh111/open-mathematics/tree/d46e0be2b6a857344a9c468e43836eace595e3e0/problems/16-hamiltonian-tetrahedralization/hard-instance). It realizes the construction of [Escalona, Fabila-Monroy and Urrutia](https://arxiv.org/abs/1210.5484). The graph fragment was selected from Brendan McKay's [planar graph data](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Run pdfLaTeX three times on [the standalone source](../long-strips.tex). It uses amsart, amsmath, amssymb, booktabs, microtype, TikZ and hyperref. All figures are inline.
