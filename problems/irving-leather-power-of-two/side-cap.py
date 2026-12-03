"""Tabulate the unknown outward side score at a cut whose other side is known."""
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
refined = runpy.run_path(str(here / "refined-four.py"))
core = refined["balanced"]
sparse = core["sparse"]
cross = core["cross"]
scores = {int(e)-8: int(v) for line in (here / "joint-cut.txt").read_text().splitlines()
          if len(fields := line.split()) == 2 and fields[0].isdigit() for e, v in [fields]}
rows = [[core["initial"](m, min(c, max(0,m*(m-1)-max(0,2*m-8)))) for c in range(49)]
        for m in range(8)]
# Each side of a cut inherits a missing perfect matching, so its total is ≤252.
rows.append([min(252,scores[c]) for c in range(49)])
condition = refined["condition"]
condition.__globals__["frontier_path"] = here / "six-cost-frontiers.txt"
tables = condition(0, rows)
vectors = sorted({v for _, v, *_ in sparse["cases"]() for v in sparse["orbit"](v)})
for left in vectors:
    blocked = cross["exhausted"](left)
    values = []
    for table in tables:
        best = max(score + sparse["mixed_term"](left, right)
                   for (right, mask), score in table.items()
                   if mask == blocked and core["room"](left, right) >= 0)
        values.append(best)
    assert all(a <= b for a, b in zip(values, values[1:]))
    print(*left, *values)
