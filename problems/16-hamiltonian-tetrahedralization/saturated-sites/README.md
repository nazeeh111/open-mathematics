# Completing the retained edges of a projected triangulation

These programs accompany [Saturated projections and Hamiltonian tetrahedralizations of convex three-polytopes](../saturated.pdf). Section 3 gives the algorithm. Sections 6 and 7 give the inputs and checks.

## Reproduce the checks

Use Python 3.10 or later with assertions enabled. No packages, downloads or input files are needed. From this directory run

```sh
python3 -B replay.py
python3 -B test_completion.py
```

The second command includes the first check. A failed assertion stops verification.

### Geometry

`replay.py` uses integer homogeneous coordinates and rational volumes. It checks supporting planes, strict separation by the projection plane, projected triangulations, reflex angles, retained edges and actual mixed crossings in each initial order. It checks all intermediate meshes, including both changes to the far boundary in the prism.

| Example | Final cells | Interior faces | Two-to-three moves | Diagonal switches |
| --- | ---: | ---: | ---: | ---: |
| Adjacent omissions | 15 | 23 | 4 | 0 |
| Monochromatic star | 17 | 26 | 4 | 0 |
| Prism | 7 | 9 | 0 | 0 |
| Prism with diagonal switches | 7 | 9 | 0 | 2 |
| Straight angle | 14 | 20 | 1 | 0 |
| Change of coloring | 9 | 12 | 0 | 0 |

For each mesh the program checks positive cell volumes, the volume sum, the exposed triangles, opposite sides at every shared face, all prescribed faces and the two end contacts. For each pair of cells it uses separating planes to certify that a common point can use only common vertices in its barycentric expressions. On the four saturated drawings it also checks the pinned ranks and the assertions about the nonnegative stress cone by rational row reduction.

### Completions

`test_completion.py` compares the algorithm with direct subset enumeration. It tests all choices of two mixed rim edges and all interior colors up to reversing the colors. For the five initial retained graphs, 99 inputs have both colors connected and an acyclic graph of monochromatic retained edges. With colors fixed, 87 of those inputs pass. The allowed switches bring the total to 98.

The test also tries all 123 nonempty choices of further prescribed edges across the five drawings. Over both groups of graphs, 1,838 inputs with acyclic monochromatic retained edges are checked against the enumeration in both modes. The test also checks rejection of 10,058 connected inputs with monochromatic cycles already present and 5,960 disconnected inputs. These counts refer to pairs of retained graphs and colorings.

## Use the algorithm

`completion.py` takes the far triangles without the cap, the retained edges including the rim, and a dictionary assigning 0 or 1 to every site. Use the same site labels throughout. The caller must supply a valid projected triangulation and retain all nonfree edges. At every interior site of degree below four or without exactly two strictly reflex spokes, retain its entire fan as well. Any further prescribed edges must belong to the given triangulation.

For the last example of the paper, try

```python
from completion import completion

faces = "016 025 035 036 125 145 146 345 346".split()
retained = "01 02 12 03 06 05 25 34 45 36 16".split()
first = {i: int(i not in "02") for i in "0123456"}
second = {i: int(i in "156") for i in "0123456"}
assert completion(faces, retained, first) is None
cost, switched, added = completion(faces, retained, second, allow_switches=False)
assert cost == (0, 1) and not switched
assert added in ({frozenset("14")}, {frozenset("46")})
```

The result gives the minimum number of remaining omissions, then the fewest additional edges among choices attaining that minimum, together with one set of switches and added edges. Either witness may be returned in a tie. The two mixed rim edges determine the marks. Set `allow_switches=False` to fix all colors.

A result of `None` reports failure for this input and these operations. A different coloring can work even for the same marks. The test does not decide existence over all meshes. The geometry checker certifies the printed examples, and the proofs of the general statements are in the paper.
