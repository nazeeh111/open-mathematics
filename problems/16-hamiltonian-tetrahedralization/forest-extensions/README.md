# Forest extensions and pentagonal paths

These files accompany [Extending forest colorings and routing paths through pentagonal regions](../forest-extensions.pdf) by Nazeeh Abdul-Hadi. The [LaTeX source](../forest-extensions.tex) contains all figures and references. Its [arXiv archive](../forest-extensions-arxiv.tar.gz) contains just that file.

The paper gives a polynomial algorithm for extending a prescribed coloring by induced forests when every uncolored vertex has degree at most twice its list size. A second version minimizes the number of monochromatic cycles when only specified triangles can be cycles. The geometry uses this minimum for a particular kind of repair. The pentagonal theorem guarantees all twenty direct requests through nine ordinary triangles. At eleven a direct request can fail. The examples can be repaired in the given geometry. The results leave the unrestricted question in TOPP 29 open.

## Small checks

From this directory use Python 3.10 or newer with assertions enabled. The programs need only the standard library. The complete Python replay was checked in Python 3.14.7.

```sh
python3 -B test_extension.py
python3 -B test_triangles.py
python3 -B family.py
python3 -B example.py
python3 -B second.py
```

- `test_extension.py` compares decisions and witnesses with exhaustive coloring on 492 small list instances, as well as rank obstructions and choices on 500 families of edge sets.
- `test_triangles.py` checks minimum costs using an independent simple-cycle search. Its tests include all 1,042 sets of allowed triangles on the cliques of orders 3 through 5, another 1,200 list instances, 720 tight blocks, explicit shared-edge conflicts and 560 marked requests on the two example maps. It also checks 2,000 selections with capacities by brute force.
- `family.py` verifies sphere incidences, distances, the removal test and all requests at five sizes through 460 vertices of the augmented sphere.
- `example.py` checks the eleven-triangle disk. Only request 03 fails directly. It tests the displayed orders and both integer realizations by exact determinants, support planes, cell incidences, volume and path searches. The sixfold volumes are 29,260 and 28,924. The second realization has a quadrangular facet. On each realization the two tested meshes together realize all twenty requests.
- `second.py` checks that the thirteen-triangle disk loses 02, 13 and 04|13 directly. It verifies nine orders with one omission each and that all five spokes are covered for every missing request.

## Using the algorithms

In the Python interfaces the graph is a list of sets of neighbors, indexed from zero. Use simple undirected graphs. Precolors are dictionaries from vertex indices to integer colors. Supply the remaining lists as a dictionary of nonempty sets of colors.

- `extension.extendible(graph, colors, lists)` tests forest extension. `extension.solve` gives a full coloring or `None`.
- `omissions.minimum(graph, colors, triangles, lists)` gives the minimum number of monochromatic cycles or `None` if no extension exists. Supply the allowed triangles as triples. `omissions.coloring` returns a minimizing coloring or `None`. Omitting the list argument gives every uncolored vertex the list `{0,1}`.
- `pentagon.table(graph)` returns the direct requests. Number the five rim sites 0 through 4 in cyclic order and start numbering ports at edge 01. For example, `(0,4,1,3)` denotes 04|13. The generator `questions()` gives each request with its rim colors and exterior edge. Pass one of these records to `one_question` to test a fixed omission set.
- `omissions.repaired(graph, allowed)` returns the feasible requests with minimum omission counts. The argument `witnesses=True` gives vertex colors instead of counts. Supply the actual eligible triangles as triples. Computing eligibility in a spatial realization and filling the full quadrangles are separate geometric steps.

## Bounded census

Use a C++17 compiler with the Clang or GCC integer built-ins. These commands were checked with Apple Clang 21.0.0. Keep assertions enabled. The last three cases take considerably longer than the small Python checks.

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Werror census.cpp -o census
./census 1 7 2
./census 1 9 0
./census 2 4 4
./census 2 6 2
./census 2 8 0
./census 3 5 2
./census 3 7 0
./census 4 6 0
```

Each run prints its three arguments, the number of recursive calls, the number checked, a histogram by interior order and elapsed seconds. A failure of one of the twenty coloring tests prints the graph and stops with code 2.

| Internal degree excess | Rim contacts | Maximum face excess | Instances checked |
|---:|---:|---:|---:|
| 1 | 7 | 2 | 182 |
| 1 | 9 | 0 | 393 |
| 2 | 4 | 4 | 71 |
| 2 | 6 | 2 | 3,265 |
| 2 | 8 | 0 | 5,098 |
| 3 | 5 | 2 | 42,162 |
| 3 | 7 | 0 | 32,198 |
| 4 | 6 | 0 | 67,115 |

All 150,484 instances passed. The count includes repetitions. The program uses a bounded search over a superset of the maps needed in the proof. Its parameters are for the eight stated cases. The census tests colorings directly and does not call the Python extension algorithms.

## Lean scope

Use Lean 4.19.0 with its standard library.

```sh
lean -t0 -s 40000 -j1 -DwarningAsError=true ForestExtensions.lean
```

The five dependency reports concern the parameter alternatives, the numerical order bound, the numerical free-spoke inequality, the five-bit approximation and the six-cycle obstruction on the explicitly listed graph. These checks use no admitted proof or problem-specific axiom. The general graph theorem, the geometric lemmas, the correctness of the census and its exhaustion of the bounded cases are arguments in the paper.

## Contributions

Nazeeh Abdul-Hadi selected the problem and directed the mathematical and verification goals. OpenAI Codex developed the proofs, examples, diagrams, tests, Lean statements and manuscript. The independent checks were internal to the project.
