# Hamiltonian equators and positive polygon flips

[LaTeX](../equator-layers.tex) · [PDF](../equator-layers.pdf) · [arXiv package](../equator-layers-arxiv.tar.gz) · [Reader’s guide](../guide.md)

The [paper](../equator-layers.pdf) characterizes the tetrahedralizations that can be built by positive flips between the two polygon triangulations on a Hamiltonian boundary cycle. It gives unrestricted and regular examples with exact distances, as well as a family with Hamiltonian dual cycles in every realization. The general existence question of TOPP 29 and the general connectivity question of TOPP 28 remain open here.

## Reproduce the checks

Run the commands in this directory with Python 3.10 or newer and a C++17 compiler supporting the GCC or Clang integer bit operations. No Python packages are needed. Leave assertions enabled in both languages. The examples below use Clang.

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -Wpedantic obstruction.cpp -o check-obstruction
./check-obstruction
python3 -B links.py
python3 -B universal.py
python3 -B six.py
python3 -B chronology.py
python3 -B packets.py
python3 -B smoke.py
python3 -B chain.py 1 2 3 4
python3 -B rings.py 2 3 4 5 6
python3 -B patch.py
```

An additional replay uses the integer example from the [companion paper on five-connected polytopes](../five-connected.pdf). Supply the path to [k26.json](../pentagons/k26.json) as the argument. From the published directory use

```sh
python3 -B patch.py ../pentagons/k26.json
```

The independent finite lower-bound checks use only the files in this directory. The large example is an illustration of the positive construction.

## What the programs verify

| Program | Checks |
| --- | --- |
| `six.py` | Checks all five-site and six-site restrictions in the sharp eight-site example, the regular mesh and the two failed edge links. |
| `obstruction.cpp` | Computes the hull by determinant signs, enumerates 1,060 cyclic orders with both four-site rims completed to cliques, and tests all tracked states by simultaneous directed source deletion. |
| `links.py` | Repeats the enumeration from scratch. It finds the crossing segment geometrically on each five-set, computes the two-arc test at every fully tracked edge fan, and checks the unique surviving order for the target block. It imports none of the other programs. |
| `universal.py` | Enumerates tetrahedralizations by filling exposed faces, checks the universal equators and transitive links, verifies the seven-site obstruction to convex projection, compares 136 positive paths with 25 meshes, and tests the three isolated octahedral meshes. |
| `chronology.py` | Enumerates the sign patterns on four through seven sites and checks both eight-site reachability tests. It builds rational examples at 8 through 12 and 17 sites, verifies the hull and cone cycle, and runs the ordinary order test through size 12. It checks a second family with a unique universal equator. In both families it also replays a traversal after exchanging two consecutive sites of the cycle. |
| `packets.py` | Independently checks chronology by a breadth-first search on triangle masks. It computes the signs by divided differences and generates the small sign patterns by assigning whole five-set constraints. |
| `smoke.py` | Compares recovery against direct cycle enumeration on every cell order of nine small meshes, including cells with three boundary faces. Also checks marked inputs, polygon orientations by cross products, all six prism reference corners and the lifting margins. |
| `chain.py` | Checks the coordinates, traversals and spatial moves of the fourteen-site block and builds exact rational chains. For the listed sizes it checks all grid and cube traversals and the three choices at each join of the layered endpoint. |
| `lifts.py` | Implements affine lower-support tests. It maintains one equality for each bipyramid and perturbs private heights to select the regular refinements. |
| `rings.py` | Builds five-connected examples with specified equators and regular Hamiltonian meshes. Tests all indexed pairs, the convex pieces in the starting cone and the common coarsening. Trigonometric values only propose rounded coordinates. Geometry, mesh and lifting checks on the resulting rational data are exact. |
| `patch.py` | Checks the twenty paths on sites and 51 triangle routings. With the large input it verifies the geometry and 77 flips, expands a 197-site cycle into two 1,601-site equators and replays 3,270 polygon flips along each, also with the triples kept together. |

In the lower-bound computation the new state counts by depth for the first block are 1, 14, 115, 716, 3,743 and 17,440. For the regular block they are 1 and 24. Both tests exclude every state through those depths. These are states of the relaxation that allows cells to be forgotten at interfaces. A state can be counted even when there is no corresponding exterior move.

For the sharp chronology threshold the sign pattern counts are 2, 10, 148 and 7,686. On the eight-site obstruction both searches fail to reach the target, with 93 ordinary states and 115 states in the relaxed test. For the twelve-site example the corresponding counts are 3,254 and 3,785. Only one of its 674 boundary cycles passes the five-site test. The proofs for arbitrary sizes identify consecutive sites on a short arc.

The four-block test has 56 sites, 2,401 grid vertices, 256 cubical vertices and 27 choices of joins for the layered endpoint. At size six the rings have 44 sites and 4,096 indexed pairs. These are finite checks. The proofs for arbitrary sizes, including the perturbations to general position, are in the paper.

## Try a mesh

`layers.py` reads a vertex mesh and an equator as one JSON object on standard input. Sites are numbered from zero. A row `[X,Y,Z,W]` with integers and positive `W` represents the point `(X/W,Y/W,Z/W)`. Each cell lists four site numbers. The equator lists the sites in cyclic order without repeating the first. For example, this prism has a nonsimplicial boundary.

```sh
printf '%s\n' '{"points":[[0,0,0,1],[2,0,0,1],[0,2,0,1],[0,0,2,1],[2,0,2,1],[0,2,2,1]],"cells":[[0,1,2,5],[0,1,4,5],[0,3,4,5]],"equator":[0,1,2,5,4,3]}' | python3 -B layers.py
```

The output gives the obstructing edges, and on success the lower and upper disks and an ordered list of the four-site flips. This routine assumes a valid face-to-face mesh of a convex polytope. It checks incidences, neighbor sidedness, volumes and the consistency of its two layering tests. It does not certify arbitrary input as a convex hull.

For use from Python, pass cells as sorted tuples. `layers.grouped_order(points,pieces,order)` takes a partition into convex pieces and returns a list of piece indices with consecutive flip lists, or `None`. Each piece is itself a sequence of cells. The caller must ensure convexity of the pieces. `recover.recover(sequence,points)` finds an oriented equator for the given cell order or returns `None`. Omitting the coordinates returns the cycle up to reversal. The optional keywords `lower` and `upper` prescribe boundary triangles on the two disks. The keywords `through` and `avoid` prescribe boundary edges to include or exclude. For example

```sh
python3 -B - <<'PY'
from recover import recover
from layers import layer_order
P = [(0,0,0,1),(2,0,0,1),(0,2,0,1),(0,0,2,1),(2,0,2,1),(0,2,2,1)]
M = [(0,1,2,5),(0,1,4,5),(0,3,4,5)]
C = recover(M,P,through=[(0,1)])
assert C and layer_order(P,M,C)['flips']==M
print(C)
PY
```

## Data files

- `block.txt` gives fourteen integer coordinate rows in alphabetical order, the two endpoint traversals, the local equator, the two rims, and six moves. A move lists the five sites and the indices omitted by its input tetrahedra.
- `orders.txt` gives the five intermediate grid traversals. Within each mesh, sort the cell words lexicographically and index them by uppercase letters followed by lowercase letters.
- `regular.txt` gives the coarsening heights, the two opposite traversals of the square in one block, its two moves, and the two other traversals.
- `patch.txt` gives the labeled triangles of the pentagonal disk, the twenty paths on sites and the triangle routings. The disk and triangle routings use the data of the five-connected companion paper. A dash uses all triangles and an asterisk omits the triangles at the apex. A slash separates two requested pairs and a vertical bar separates their paths.
- `base-cycle.txt` gives the equator of the sphere with the 78 pentagons coned to temporary sites numbered from 119, in the patch order of the large example.
