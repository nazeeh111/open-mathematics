# Full angular fans

The [paper](../angular-fans.pdf) studies tetrahedralizations containing the
full fan at a specified pair of vertices. A dual path follows successive
tetrahedra across shared triangular faces. The examples have a unique
completion of the fan, yet regular flips can turn that completion into a
mesh with a spanning dual path or cycle.

## Reproduction

Run both commands from this directory with Python 3.10 or later. They
need only the standard library, read no data files and use assertions.
Leave Python optimization disabled.

```sh
python3 -B verify.py
python3 -B check_small.py
```

The first program verifies the fourteen polynomial bounds in Table 1,
the six-vertex change of diagonal and the ten examples below. The path
column counts the paths in the cover of the forced mesh. The last two
columns count tetrahedra after all middle flips and in the displayed
cycle. The cycle uses the side flips on a chain and the middle flips
on a circle.

| Arrangement | Blocks | Vertices | Forced cells | Paths | All middle flips | Cycle cells |
|---|---:|---:|---:|---:|---:|---:|
| Chain | 1 | 9 | 12 | 2 | 11 | 10 |
| Chain | 2 | 15 | 25 | 3 | 23 | 21 |
| Chain | 5 | 33 | 64 | 6 | 59 | 54 |
| Circle | 2 | 14 | 26 | 2 | 24 | 24 |
| Circle | 3 | 20 | 39 | 3 | 36 | 36 |
| Circle | 4 | 26 | 52 | 4 | 48 | 48 |
| Circle | 5 | 32 | 65 | 5 | 60 | 60 |
| Circle | 8 | 50 | 104 | 8 | 96 | 96 |
| Circle | 12 | 74 | 156 | 12 | 144 | 144 |
| Circle | 16 | 98 | 208 | 16 | 192 | 192 |

## Geometry and paths

The coordinate generator uses the two six-periodic second differences
from the paper. Only the proposal for the rounded circular rows uses
floating point. The program then applies the stated rational perturbation
and clears denominators. Determinants, comparisons, interpolations and
event orders are exact. For nonpole index `i` starting at zero the
lifting height of the resulting integer row is
`10**24 * base + (i+1)**4`. The base is `i*i` on a chain and one on a
circle. Both pole heights are zero.

The program checks the hull, facial triangles, angular order, every
forced choice across a face, lower supports, all intersections in the
shelling, the local flip orientations and the dual adjacencies. A common
lifting replaces the height of each omitted ray by linear interpolation
on the cone between its neighbors. The program checks all strict
inequalities, the exact five-point ties and the two directions in which
each tie splits.

Each block allows five choices, namely no change, the middle flip, either
side flip or both side flips. For up to three blocks the lifting tests
cover all maximal compatible choices. Larger tests include both uniform
choices and a mixed one. For up to two blocks the program constructs all
`5**k` compatible meshes and compares their edge sets and boundaries.
It checks the marked sets in the chain obstruction and the explicit
cycles after the side flips. It verifies paths for all subsets of middle
flips through five blocks. In larger circles it tests no middle flips,
all of them, all except the first and the even-indexed blocks.

## Independent distance check

The second program shares only the coordinate and height generator. It
recomputes determinants by fraction-free elimination, reconstructs the
forced mesh from the lower hull and searches the geometric flip graph
breadth first. It uses every available two-to-three and three-to-two
flip. A separate search in each tested dual decides whether there is a
spanning path or cycle. A reported state count includes every distinct
mesh through the first distance at which a cycle occurs.

The program checks all 30 compatible starting meshes on the one- and
two-block chains, and all four middle-flip choices on the two-block
circle. Each symbol describes one block.

| Symbol | Choice |
|---|---|
| `-` | None |
| `M` | Middle |
| `L` | Left side |
| `R` | Right side |
| `B` | Both sides |

For example, the two-block chain starts at path distance two and cycle
distance four. After both middle flips (`MM`) the path distance is zero
and the cycle distance is six. This last search reaches 13,249 distinct
meshes through distance six. For starts involving side flips the program
asserts the cycle formula and reports the path distance as a separate
observation. The paper proves the general lower bounds. These finite
searches concern specified starting meshes and leave the unrestricted
existence problem open.
