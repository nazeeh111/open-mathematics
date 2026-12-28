# Corner intervals

These are the checks and the Boolean formula for [Forbidden corner pairs, missed faces and marked tetrahedralizations](../corner-intervals.pdf). The argument for arbitrary order is in the paper. The finite checks exercise its constructions and verify the fixed data used in the examples.

## Running the checks

Run from this directory with Python 3.10 or later and a C++17 compiler supporting the population-count builtin, such as Clang or GCC. The Python code uses the standard library. Leave assertions enabled in both languages.

```sh
python3 -B smoke.py
python3 -B blocks.py 8
python3 -B wheels.py 1 2 3 5
clang++ -std=c++17 -O3 -Wall -Wextra hall.cpp -o hall
./hall
```

For a shorter run, use `python3 -B blocks.py 6`, `python3 -B wheels.py 1` and `./hall 8`. The last argument to `hall` caps the order of the input graphs. The full run checks more than four billion nonempty families counted with the root and the test.

## Input graphs and Hall tests

The two text files use the ASCII rotation format of [plantri](https://users.cecs.anu.edu.au/~bdm/plantri/), version 5.8. Each line has the number of vertices, followed by the cyclic neighbor lists separated by commas. The letters start with `a` for vertex zero. The files can be regenerated with the following calls, keeping standard output in order.

```sh
for n in 4 5 6 7 8 9
do
  plantri -a -c3 "$n"
done > regenerated-simple.txt
for n in 6 7 8 9 10 11 12
do
  plantri -a -c4 "$n"
done > regenerated-four.txt
```

The checks use only the supplied maps. The proof does not depend on completeness of a generator's output.

For each nonempty family of available triangles, `hall.cpp` minimizes the capacity separately at each site. It checks the free-partner bound on both files, with the multiplicity restriction at separating sites. In the four-connected file it also checks the fixed-partner test. Every deficiency there must be one and must already contain one of the two fan obstructions with all off-rim sites of that obstruction at capacity one. An increase in any site's capacity therefore removes that particular deficiency.

| File | Graphs | Roots | Free tests | Fixed tests | Deficient fixed tests |
| --- | ---: | ---: | ---: | ---: | ---: |
| simple.txt | 73 | 2,832 | 18,316,176 | 0 | 0 |
| four.txt | 130 | 7,344 | 2,930,994,000 | 1,465,493,328 | 15,670 |

## Orientations and counts

`blocks.py` uses `simple.txt`. It enumerates the edge directions consistent with the two poles and the fixed edge into the third root site. For each bipolar orientation it tests all choices of the other sites' incoming or outgoing intervals. It shortens double edges by exchanging their triangle owners and compares termination with the private edge condition. Separately it enumerates connected color classes, computes graph beta invariants by independent-set partitions, and counts minimum-excess orientations by deleting eligible sets of sinks.

Through order eight the input has 23 graphs and 732 rooted turns. The check examines 250,304 block choices and finds 59,173 reduced representations of 12,647 cycles. The minimum-excess count totals 27,547 representations. The polygon and wheel product applies to 10,620 cycles, of which 790 have a wheel.

## The formula

`intervals.py` reads a JSON object on standard input. Give it a simple triangulated sphere, the ordered corners `[x,y,z]` of a face, and the open edges as pairs of integers. The turn uses the sides through `y`. The open edges are input data. In a geometric application they must pass the strict crossing test of the paper and exclude the rim sides.

```sh
python3 -B intervals.py <<'JSON'
{"triangles":[[0,1,2],[0,1,3],[0,2,3],[1,2,3]],"turn":[0,1,2],"open":[]}
JSON
```

The result is a DIMACS formula. Each `c gap i g` comment identifies variable `g` as the omission indicator for triangle number `i`, counting triangles from zero. Minimize the number of true omission indicators to minimize the single-round cost. A `c block b v ...` comment identifies the block variable `b` at site `v` and lists the other ends of its spokes. Boolean satisfiability only tests feasibility. The code does not assume that every feasible formula has a solution with few omissions.

`smoke.py` reads back the DIMACS text and solves seven small instances by exhaustive branching with unit propagation. On the ten-site map it checks all three turns with no open sides and three abstract choices of a single available side at the failing turn.

## Rational constructions

`wheels.py` uses the ten-site map and its base coordinates from [Corner assignments, cycles in cubic plane graphs and marked tetrahedralizations](https://github.com/nazeeh111/open-mathematics/blob/6af2468d02eac52fdb83851a8663ada272f45011/problems/16-hamiltonian-tetrahedralization/corner-assignments.tex). It checks the three path counts by a subset recurrence and constructs the larger maps by replacing prism nodes. Coordinates are rational throughout. A fixed-precision integer square root gives rational approximations to the projected incenter weights. Exact tests then check the actual supports and crossings. The search limits for these approximations and scales are for the listed tests. The all-order existence proof in the paper chooses stacking points using strict inequalities.

The program verifies the separation of the closed neighborhoods, constructs both marked orders and checks volumes, face multiplicities, opposite sides and both marks. It also generates and evaluates the single-round formula using a witness derived from the explicitly expanded cycle. The two-step route uses a second strict move on an output of each first move. The lower bounds for arbitrary sequences use the charging argument in the paper.

| k | Vertices | Open old sides | Cells in one round | Cells in two rounds | Variables | Clauses |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 86 | 81 | 168 | 167 | 4,769 | 25,115 |
| 2 | 164 | 159 | 327 | 325 | 9,419 | 49,775 |
| 3 | 242 | 237 | 486 | 483 | 14,069 | 74,435 |
| 5 | 398 | 393 | 804 | 799 | 23,369 | 123,755 |
