"""Generate the pure coefficient-four prefixes modulo the existing unit symmetries."""
from pathlib import Path
import runpy

cross = runpy.run_path(str(Path(__file__).with_name("cross-cells.py")))
rows = set()
for raw, counts, cost, pattern in cross["build"]():
    if pattern or sum(counts) != 4 or max(counts) != 4:
        continue
    assert counts[-1] == 4
    raw = list(raw)
    # The untouched complementary units still hold their original women.
    # Of their eight directed cross edges retain a matching in one direction.
    for i in range(4):
        for j in range(4):
            if i // 2 != j // 2 and (i, j) not in ((0, 2), (1, 3)):
                raw[15+i] &= ~(1 << j)
    rows.add(tuple(raw))
assert len(rows) == 3
for row in sorted(rows):
    print(*row)
