# Independent calculations and attempted falsification

Run from the [monotonicity directory](../) in the full repository. The [primary replay](../anc/replay.sh) can also run in the extracted arXiv package.

```sh
sh audit/replay.sh
```

Use a C++17 compiler with signed 128-bit integers and the signed-overflow and shift sanitizers, and Python 3 with assertions enabled. The script creates a fresh output directory, checks the earlier examples, tests the scaled-loss bound, computes a second set of continuous and discrete cost enclosures and verifies their coverage. The last line should be `All alternate comparisons passed`.

## Independent arithmetic

| File | Check |
| --- | --- |
| [derivatives.py](derivatives.py) and [series.py](series.py) | Derivative remainders, normalization, the small-budget accumulator and both binomial expansions. |
| [small.py](small.py) | For a small quota, use direct sums through total horizon 127 and a signed expansion on intervals through infinity. |
| [large.cpp](large.cpp) | For $k\ge5$ and $M\ge6$, subdivide again on a $2^{-52}$ lattice and use separate Taylor enclosures and signed ratio increments. |
| [rect.cpp](rect.cpp) | Use the same input rectangles and actions. Recompute the finite Bellman bound with a different grid arithmetic and bound the jump via the inverse power parameter. No primary C++ header is used. |
| [domains.py](domains.py) and [tri.cpp](tri.cpp) | Enclose parameter regions again and use the distribution function of the triangular kernel. The spline proposal generator is shared. |
| [coverage.py](coverage.py) | Check the scalar bounds and the union of the parameter ranges by rational arithmetic. A table alone cannot establish its local estimates. |

The implementations use the same mathematical lemmas. The second calculation can give different enclosures. Each must clear $1/1000$ in every applicable region. The [archived rectangle](../verified/alternate-rows.txt) and [region](../verified/alternate-regions.txt) outputs can be checked with

```sh
python3 -I -B audit/coverage.py anc verified/alternate-rows.txt verified/alternate-regions.txt
```

## Original laws and shared cells

The [law tests](laws.py) reconstruct shorter-horizon policy masses and compare the entire coverage curve with the prophet polynomial on each linear piece. On the longer side they solve the Bellman recursion for an actual law. The [prior checks](prior.sh) include the obstructions to uniform rejection deletion and odds dilation. Failure of those transfers does not imply failure of the optimized inequality.

[The cell calculation](cell.py) tests 80 trees with 3,488 interior histories. For $k=M=2$, the histories selection–rejection and rejection–selection reach the same state with posterior deletion masses $1$ and $2/3$. Keeping only the state would lose this distinction. The two conditional inequalities and the final telescope are checked exactly.

## Negative controls

Pass the fresh `anc/run.*` directory printed by the primary replay to `python3 -I -B audit/challenge.py` as its only argument. This requires the freshly compiled `bands` executable. The program checks rejection of missing rows, duplicates, false bounds, disabled assertions and an inadequate spline comparison. It leaves the altered fixtures in a new subdirectory. The archived evidence and inputs remain unchanged.
