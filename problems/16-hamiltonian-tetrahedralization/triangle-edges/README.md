# Triangle transversals and Hamiltonian tetrahedralizations

[Paper](../triangle-transversals.pdf) · [LaTeX](../triangle-transversals.tex) · [Submission package](../triangle-transversals-arxiv.tar.gz) · [Lean scope](../lean/README.md#triangle-transversals)

Let $H$ be the graph of the given convex three-polytope. If deleting at most two edges makes $H$ triangle-free, there is a vertex-only tetrahedralization with a common apex and a Hamiltonian path across triangular faces. This includes separating three-cycles in the test. There is no degree bound or bound on facet sizes. When $H$ is triangle-free one choice of degree-three apex gives a Hamiltonian cycle or a path with any two distinct rim edges as endpoint contacts. One may specify a vertex the apex must avoid.

The paper also gives a replacement theorem at triangular sections. Its local conditions allow an internal visit where one side of the section is a diagonal in a common polygonal facet. The [eight-vertex example](../gluing/seam.md) explains why the two used faces of the host owner matter. In the notation there, the new path is
`xpac, pcar, parq, paqb, pbqr, pbcr, ypbc`.
The first and last tetrahedra stay in place.

These theorems leave [TOPP 29](https://topp.openproblem.net/p29) open in general. A failed common-apex test would exclude only constructions of that form.

## Constructing a mesh

Use Python 3.10 or newer from this directory, with assertions enabled. [cones.py](cones.py) takes the cyclic vertex lists of the unsplit facets of a convex three-polytope, either as a list or under the key `facets`. The integer labels need not be consecutive. The constructor assumes the facet lists form the stated polytope. It does not test realizability. For the examples, exact support tests are part of a separate check.

```sh
python3 -c 'import json; print(json.dumps(json.load(open("examples.json"))[0]["facets"]))' > prisms-input.json
python3 cones.py prisms-input.json
python3 cones.py prisms-input.json --ports 0 1 3 12
python3 cones.py prisms-input.json --avoid 2
```

The output gives tetrahedra in order. A true `cycle` means the order also closes. The first prism example uses apex 2. The command with `--ports` specifies rim edges $\{0,1\}$ and $\{3,12\}$ in order. Run without marks first to see the available rim. The contact and avoidance guarantees are for triangle-free input.

The constructor searches the candidate apices and deletion sets from the proof. It reuses the polygon matching and triangulation routines in [cone.py](../simple/cone.py) and the deletion queue from [girth.py](../simple/girth.py). In parity mode `contracted` records the sides ignored in the degree test. The switches still use the full circuits. In coloring mode the procedure checks the special configurations directly, including the coloring of each surviving diamond. A separate function `cap_passage` takes the nonsection facets of a child, the triangle, the host apex, its flat sides and the ordered list of used contacts.

## Replaying the certificates

```sh
python3 verify.py
python3 examples.py
python3 verify.py
```

[examples.py](examples.py) regenerates [examples.json](examples.json) using a rational harmonic drawing of the dual, a lifting with unit stresses and polarity. It clears denominators before verification. [verify.py](verify.py) starts from integer coordinates and the listed cells. It has no dependency on the constructor. It checks supporting planes, extremality, cyclic facet orders, incidences, nonzero volumes, total determinant volume, whole-face adjacency, contacts and every pair of cells. The circuit test uses signed minors of four or five homogeneous rows. A common positive spatial rescaling and positive scaling of individual rows keep the arithmetic small without changing any circuit signs.

| Input | Vertices | Checks |
| --- | ---: | --- |
| Three nonagonal prisms | 46 | Two cycles at different apices and a marked path, 77 cells each |
| Two families of triangles sharing edges | 38 | Ten three-cycles, six separating, and a 66-cell path |
| Eight-vertex obstruction | 8 | Both failed meshes tested over all cell permutations and a seven-cell replacement checked |
| Three sections with no flat side | 11 each | All three choices of a pair of used contacts |
| One flat side | 11 | Two host neighbors retained |
| Two flat sides | 10 | The endpoint contact retained |

The run visits 394 cells counted over all meshes and checks 11,332 pairs. The verifier also requires rejection after corrupting the contact, the flat-side list, the order or the point list.

## Finite map census

With [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/) on the search path, run

```sh
for n in 4 5 6 7 8 9 10 11
do
  plantri -pc3m3a "$n"
done | python3 census.py
```

[census.py](census.py) reconstructs the faces, classifies the graphs independently of the constructor and checks each qualifying mesh with [the earlier facet verifier](../simple/check.py). It found 1,208 eligible maps among 475,771. There were 5, 48 and 1,155 maps with minimum transversal size zero, one and two respectively. The five triangle-free maps gave 81 contact pairs and 76 even demands summed over the chosen apices. The enumeration checks the construction on finite inputs. The proofs in the paper cover all orders.

## Contributions

Nazeeh Abdul-Hadi selected the problem, directed the research and specified the exact geometry, all-mesh criterion and verification requirements. OpenAI Codex contributed to the discovery, proofs, software, formal verification and manuscript. Independent Codex readings of the arguments were internal checks. The preprint has not been peer reviewed.
