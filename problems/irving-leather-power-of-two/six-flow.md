# Projecting inherited missing matchings to a three-unit market

Inside three marked units, the old missing perfect matchings occupy exactly four edges each. Each restricts to a partial matching between the six men and the six women, as proved by the [opposite-bin degree identity](lean/MissingFactors.md). Let G be the graph of pairs still unused after the central cut and a prefix inside the three units. Its vertices have degree at most four because the central exchange has used both same-unit partners. For a parent with f missing factors, their union lies in G and supplies 4f distinct edges with degree at most f on both shores.

For every subset A of the six men, at most f(6−|A|) edges can come from other men. A woman with d neighbors in A can accept at most min(f,d) edges from A. If the sum of these two bounds is less than 4f, the history is impossible. This is the bipartite flow cut with capacity f at each vertex and unit capacity on candidate edges. Choices failing it may be discarded at any step, including inside the six-person suffix computation. Testing every A decides this relaxed capacity problem. The actual missing factors may obey further restrictions.

An inexpensive sufficient test uses a four-color edge coloring of G into matchings. The largest f colors, for f≤4, contain at least the ceiling of f times the number of edges divided by four. For f≥4 all edges can be used in this relaxation. These shortcuts only skip a feasibility test when it would pass.

Generate the six frontier files with these commands from the problem directory. Each row contains the boundary count for every marked-unit subset as in the [six-person enumeration](missing-factor.md).

```sh
c++ -O3 -std=c++17 cut-block.cpp -o six-flow.local
for f in 1 2 3 4 5 6; do
  ./six-flow.local 6 3 proper 0 "$((24-4*f))" "$f" | diff - "six-flow-$f.txt"
done
```

For all six factor counts these frontiers are identical, row by row, to the ordinary cost-limited frontier at cost 24−4f. The projection therefore rules out no additional Pareto row in this test. The restricted-cost tables can still improve a computation that previously imposed only a scalar bound at that global triple cost. To intersect the per-factor and per-local-cost rows, run `python3 refined-four.py six-cost-frontiers.txt 252 --flow` after building the executables in [the first-rotation proof](refined-four.md).

The [combined run](refined-four-flow.txt) lowers the ceiling at 63 stable pairs from 296 to 295 and leaves the unrestricted ceiling at 311.
