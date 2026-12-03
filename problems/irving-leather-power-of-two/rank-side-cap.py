"""Export exact directional-rank refinements of the known-prefix cut cap."""
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
comp = runpy.run_path(str(here / "rank-five.py"))
core, sparse, cross = (comp[k] for k in ("core", "sparse", "cross"))
plain = {}
for line in (here / "side-cap.txt").read_text().splitlines():
    row = list(map(int, line.split()))
    plain[tuple(row[:6])] = row[6:]


def save(tables, restriction):
    for q, rows in tables.items():
        results = {}
        for left, basic in plain.items():
            blocked = cross["exhausted"](left)
            previous = -1
            vals = []
            for d, row in enumerate(rows):
                if not row:
                    vals.append(basic[d])
                    continue
                for (right, mask), x in row.items():
                    if mask == blocked and core["room"](left, right) >= 0:
                        key = right, mask
                        x = min(x, restriction[d].get(key, x))
                        previous = max(previous, x + sparse["mixed_term"](left, right))
                # No feasible coefficient vector rules out this exact-rank suffix.
                vals.append(min(basic[d], previous) if previous >= 0 else basic[d])
            results[left] = vals
        with (here / f"side-cap-rank-{q}.txt").open("w") as out:
            for key, values in sorted(results.items()):
                print(*key, *values, file=out)


comp["run"](900, maxq=4, condition=True, export_tables=save)
