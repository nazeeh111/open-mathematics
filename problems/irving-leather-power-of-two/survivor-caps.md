# Cost bounds for surviving full cuts

Run `python3 rank-three.py --export-survivor-caps` in this directory after building the dependencies in [the rank-three replay](rank-three.md). It writes [survivor-caps.json](survivor-caps.json) and stops before the rank-three and rank-four calculations.

For an eight-person-per-side normalized rotation interval let \(c\) be an upper bound on its total rotation cost, including retained marked swaps. Read a column indexed by \(c\) from 0 through 56. A stable-pair budget \(E\) corresponds to \(c=E-8\). Let \(h\) be a guaranteed lower bound on the strict-head cost of the earliest full cut, indexed from 0 through 8. A larger established minimum can be rounded down to 8.

| JSON lookup | Hypothesis |
|---|---|
| `exact_one[h][c]` | Exactly one full cut. |
| `exact_two[str(r)][h][c]` | Exactly two full cuts, with \(r\) marked swaps changing between them, \(r\in\{2,3,4\}\). |
| `rank_two[c]` | The full-cut lattice has rank two, including a chain of three cuts and a square of four. |

All entries are upper bounds on the number of ideals. Zero rules out that parameter cell. The exact-one and exact-two tables are computed before feedback from exact cardinalities, as described in [the exact-survivor proof](rank-three.md). For rank two choose a middle cut, build each one-advance side with exact-survivor bounds, and join the two scores over all six unordered changed-mark type pairs. Each side with \(r\) changed swaps costs at least \(2r\). The cumulative maximum over feasible cost splits bounds every instance with budget at most \(c\). For other subintervals use a cardinality-specific row only when its hypothesis holds.
