# Descent within a score class

A prime 13-vertex tournament is a strict local minimum under cyclic triangle switches. Each of its 91 switches adds at least 643 simple directed cycles. Yet every one of its 78 single-edge reversals decreases the count. Thus the [necessary score-class condition](triangle-switch.md) can hold with every single edge still violating the counterexample condition.

The vertices are residues modulo 13. Each vertex beats vertices at offsets 1,3,4,7,8,11 (row mask 2458). The original total is 1,227,986. The six single-edge changes range from −53,433 to −43,245 and each occurs 13 times. After any one of the 91 triangle switches, every single-edge reversal still gives a decrease in the switched tournament. The [direct checker](score-basin-check.cpp) obtains the original and modified totals by growing cycles from their least vertex. It independently finds the nondecreasing edges at each adjacent tournament by counting simple paths between its ordered endpoints. [Recount and multiplicities](score-basin-check.txt)

## Sampling local minima

The [search](score-basin.cpp) begins with prime tournaments in which every triangle edge having a two-edge return path also has a two-edge shortcut. Random orientations and cyclic starts (plus one randomly joined vertex at even order) supply the initial examples. All moves reverse a directed triangle and hence preserve labeled outdegrees. At each step the search takes a strictly downhill switch when available. In two out of every three runs it prefers downhill moves preserving the initial structural conditions. In the other runs it chooses unrestricted steepest descent. At a tie it tries up to six previously unvisited equal-cost moves before reporting a plateau. A reported strict minimum has genuinely greater total at every adjacent switch.

For each triangle the computation uses the exact switch identity. For consecutive arcs through a middle vertex v, cycles using exactly those two edges correspond to returning paths with at least one internal vertex in the graph with v removed. Summing this count in both cyclic orientations gives the sum of the two opposite endpoint path counts of length at least two in that deletion. The [cycle-gradient recurrence](trap_search_gradient.hpp) produces these endpoint counts. Adding these three contributions, the three individual changes and 3 yields the exact switch difference. The program checks the nondecreasing arcs at each visited state and after every directed triangle switch of each reported terminal state.

In the [172-run transcript](score-basin.txt) two runs reached strict prime minima at order 13, and the other 170 terminated on plateaus. All states checked had decreasing edges. None of their nondecreasing-arc graphs contained a directed cycle. This is a bounded search. The [separate rotational construction](score-basin-W.md) gives examples with a directed cycle of nondecreasing arcs.

As a local perturbation test, flip up to three single edges from the displayed circulant, retaining one representative per cyclic rotation of the flip set. Check primality and the shortcut condition, then evaluate every triangle switch on each surviving tournament. At radius two one representative was a strict minimum. It had 58 decreasing edges, 20 increasing or tied edges and minimum switch change +256. At radius three there were two surviving strict minima. No tested state or triangle-switch neighbor of a strict minimum in this census had a directed cycle of nondecreasing arcs. [Radius census](score-basin-nearby.txt)

## Reproduction

```sh
c++ -O3 -std=c++17 score-basin.cpp -o score-basin.local
./score-basin.local 10 60
./score-basin.local 11 60
./score-basin.local 12 32
./score-basin.local 13 20
./score-basin.local nearby 0
./score-basin.local nearby 1
./score-basin.local nearby 2
./score-basin.local nearby 3
c++ -O3 -std=c++17 score-basin-check.cpp -o score-basin-check.local
./score-basin-check.local | diff - score-basin-check.txt
```
