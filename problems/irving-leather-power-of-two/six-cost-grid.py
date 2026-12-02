"""Generate rounded-up six-person cost frontiers from an exact replay."""
from pathlib import Path
import sys

rows = {}
for line in Path(sys.argv[1]).read_text().splitlines():
    cost, row = line.split(maxsplit=1)
    rows.setdefault(int(cost), []).append(row)
for cost in range(25):
    upper = 4 * ((cost + 3) // 4)
    for row in rows[upper]:
        print(cost, row)
