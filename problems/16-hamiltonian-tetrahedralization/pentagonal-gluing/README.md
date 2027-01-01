# Prescribed pairs and pentagonal gluing

[Preprint](../pentagonal-gluing.pdf) · [LaTeX](../pentagonal-gluing.tex) · [Self-contained arXiv source](../pentagonal-gluing-arxiv.tar.gz)

Think of five possible doors. A single visit uses one of ten pairs. Two visits use one of ten ways of pairing four doors without crossings. Theorem 1.1 supplies all twenty choices at any degree-five vertex incident only with triangular facets, provided the original graph is five-connected and the vertices beyond two steps from some center induce a forest. Each choice can use its own mesh. Section 10 includes polygonal facets elsewhere, permits a first step across any incident facet and explains how to replace one visit at a triangular cut.

The local theorem allows several disks to be substituted for independent degree-five sites, each with all twenty choices. An entire tree can be assembled this way. The center used to check the forest condition can change between disks. A full tree of height at least two in Section 11 gives an example where no center works on the assembled graph. That example still has a single cone serving every request.

The article proves a sufficient condition. The [pentagonal reduction](../pentagonal-reduction.pdf) asks for less information at each opening, but applies to a wider class of disks. Both the general pentagonal test and [TOPP 29](https://topp.openproblem.net/p29) remain open here.

## Replaying the matching calculations

Run these commands in this directory with assertions enabled. The Python programs need Python 3.10 or later and the adjacent [blue-forests](../blue-forests/) directory. The C++17 program has no other inputs. Both use only standard libraries.

```sh
python3 -B openings.py
c++ -std=c++17 -O2 -Wall -Wextra -Wpedantic -Werror comprehensive.cpp -o comprehensive
./comprehensive
```

If the forest sources are elsewhere, pass their directory to `openings.py` as its one argument. Both implementations build the finite tables from the combinatorial data. Run the [forest checks](../blue-forests/) as well to verify the earlier green-opening calculation.

* [red.py](red.py) tests strips and the five types of red opening. [cycles.py](cycles.py) forms the circular lists around a blue site. [expose.py](expose.py) checks the cases where one must look inside a strip.
* [chambers.py](chambers.py) and [slots.py](slots.py) handle replacements, including substitutions opposite one another on a blue edge. The simultaneous closure gives 949 prefix entries. The 514 permitted initial labels avoid all three searches that would need the interior of a hidden region.
* [trigates.py](trigates.py) checks the three possible pairs and a cycle at a triangular opening. The C++ program independently checks the joins. Beyond the ordinary four-sided step there are 42 fixed products, 2,534 products involving one variable strip and 781,684 involving two.
* [comprehensive.cpp](comprehensive.cpp) uses a separate implementation with two-colorings of sites. The search for repairs enumerates actual exposed triangles. Compare the first five columns after each level number with the sixteen rows of the exposure table in Section 6. Earlier raw counts can differ because the two programs remove redundant tables at different stages.

## Binary trees and the integer examples

```sh
python3 -B branching.py
python3 -B forkcheck.py
python3 -B branchflips.py
python3 -B binary_data.py
python3 -B leafcycles.py
```

[branching.py](branching.py) uses [integer coordinates](branching.json) and can emit the explicit meshes, paths and exchange data with `--json`. [forkcheck.py](forkcheck.py) counts requests independently from the dual edges. The fixed cone serves 10, 16 and 20 choices at heights zero, one and at least two respectively. [branchflips.py](branchflips.py) verifies the local exchanges and exhausts the immediate flip neighbors of the specified cone in the sharp example. It does not exclude other meshes. [leafcycles.py](leafcycles.py) checks all eleven ways a vertex outside a leaf can see its rim, and all five possible positions of the root pole on a child rim.

## Formal statements and limits

```sh
lean -t0 -s 40000 -j1 -DwarningAsError=true Recenter.lean
lean -t0 -s 40000 -j1 -DwarningAsError=true BinaryLeaf.lean
```

Lean 4.19.0 and its standard library suffice. [Recenter.lean](Recenter.lean) proves the change of center from the explicit incidence data. [The scope note](RECENTER.md) describes the ten dependency reports and a separate plantri check through 22 vertices. [BinaryLeaf.lean](BinaryLeaf.lean) gives seven reports for a particular 18-vertex example, including the exhaustive search for a path omitting at most one cell between the chosen contacts. [binary_data.py](binary_data.py) compares the points, triangles, adjacency and rim with the Python inputs. No added axiom or proof placeholder is used.

Deriving the incidences from a triangulated sphere, justifying the geometric exchanges and passing from finite tables to arbitrary trees are parts of the written proof. Neither Lean file proves general existence.
