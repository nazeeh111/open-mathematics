# Enumerating a rational polytope by specialization

`specialize.py` takes a full-dimensional convex vertex configuration in three dimensions, enumerates the triangulations of one uniform perturbation, and recovers every triangulation of the original input. It checks Hamiltonian paths in the duals **after** recovery. The default output includes counts, the histogram of lift multiplicities and a first path in original vertex labels when one exists. The search is exponential and intended for small configurations. [Specialization theorem](README.md) · [Underlying exact enumerator](../obstruction/README.md)

Run from this directory with Python 3 and the standard library. A coordinate file contains a JSON array of triples, with integers or rational strings such as `"3/7"`. The order of the input triples gives the labels starting at 0. Use `-` to read standard input. With no filename the command uses the unit cube. The optional `--list` includes every distinct original filling, the number of nearby lifts specializing to it, and a spanning path or `null`. The optional `--check-direct` compares the entire recovered set of labeled cell lists to an exhaustive enumeration at the original coordinates.

```sh
python3 specialize.py --check-direct
python3 specialize.py ../obstruction/prism.json --list --check-direct
```

## Choosing an exact perturbation

For a rational input $p_i$, set $v_i=(i,i^2,i^3)$ and $p_i(t)=p_i+t v_i$. For every increasing quadruple $I$, its oriented determinant $D_I(t)$ is a polynomial of degree three. The leading coefficient is the positive Vandermonde product of the six differences $j-i$ over pairs of labels in $I$. Its other coefficients are obtained exactly from its values at $0,1,-1$. Thus no polynomial is identically zero, including those on quadruples coplanar at zero.

For each $D_I(t)=\sum_k a_k t^k$, take the first nonzero coefficient $a_j$. Put $S_I=\sum_{k>j}|a_k|$. Use the minimum of 1 and all the rational bounds $|a_j|/(2S_I)$ with $S_I>0$ as the step $e$. For $0<t\le e$, dividing the polynomial by $t^j$ leaves a tail of absolute value at most $tS_I\le |a_j|/2$. Consequently every determinant is nonzero and has the same sign throughout this interval. The rule uses no floating-point predicate or tolerance.

In uniform rank four, all circuit signs are determined by the four-point determinants, as are the supporting-triple tests. Hence the set of labeled tetrahedralizations is constant on this interval and is the same as on arbitrarily small positive steps, where the specialization theorem applies. The endpoint itself need not meet a separate geometric displacement bound. The input check also verifies full dimension and extremality: the intersection of all supporting facets containing each input label must contain that label alone. Integer scaling before the enumeration preserves all signs.

At the original coordinates, the program enumerates supporting facets from their triples and flags each coplanar quadruple that lies on no such facet. Reject any uniform triangulation containing one of these flagged cells. Remove all flat cells from every eligible uniform triangulation, deduplicate the resulting labeled cell collections, and search each recovered dual once. The theorem supplies both validity and surjectivity of this procedure. A match in the optional direct replay tests those steps, including all cell labels. Both methods share the underlying enumeration and graph-search routines.

## Replays

All five runs below matched direct enumeration of the original labeled tetrahedralizations. Each entry in the fiber column is written as `number of lifts × number of original fillings`. The last two columns classify the recovered fillings.

| Input | Exact step | Uniform | Rejected | Recovered | Fibers | Hamiltonian | No path |
|---|---:|---:|---:|---:|---|---:|---:|
| Unit cube | 1/8442 | 128 | 54 | 74 | 1 × 74 | 52 | 22 |
| Triangular prism | 1/1290 | 6 | 0 | 6 | 1 × 6 | 6 | 0 |
| One interior coplanar quadruple | 100/125437 | 128 | 9 | 119 | 1 × 119 | 113 | 6 |
| Pentagonal pyramid | 625/7327 | 6 | 0 | 5 | 1 × 4, 2 × 1 | 5 | 0 |
| Two pentagonal facets | 12500/223579 | 6236 | 0 | 4365 | 1 × 2744, 2 × 1496, 4 × 125 | 4165 | 200 |

The cube has twelve coplanar quadruples, six on supporting squares and six in nonsupporting planes. Its 54 rejections illustrate why deleting all flat cells from every uniform triangulation fails. The two pentagons illustrate how many nearby triangulations can project to the same target. The table concerns these rational inputs and their specified label order.

To reproduce the three remaining rows using their owning coordinate fixtures:

```sh
python3 -B - <<'PY'
from pathlib import Path
from runpy import run_path
import sys
from specialize import solve

interior = run_path("interior/verify.py")["at_zero"]
pyramid = run_path("polygon/verify.py")["at_zero"]
sys.path.insert(0, str(Path("polygon").resolve()))
two = run_path("polygon/two_pentagons.py")["points"](0)
for name, points in [("interior", interior), ("pyramid", pyramid), ("two", two)]:
    result = solve(points, check_direct=True)
    print(name, {k:v for k,v in result.items() if k != "first_hamiltonian_path"})
PY
```
