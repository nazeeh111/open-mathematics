"""Check the exported table format, monotonicities, and cost floors."""

from hashlib import sha256
import json
from pathlib import Path

data = Path(__file__).with_name("survivor-caps.json").read_bytes()
caps = json.loads(data)
assert set(caps) == {"exact_one", "exact_two", "rank_two"}
assert set(caps["exact_two"]) == {"2", "3", "4"}
for r in (0, 2, 3, 4):
    rows = caps["exact_one"] if r == 0 else caps["exact_two"][str(r)]
    assert len(rows) == 9
    for h, row in enumerate(rows):
        assert len(row) == 57 and all(type(x) is int and x >= 0 for x in row)
        assert row == sorted(row)
        assert not any(row[:8 + 2 * r + h])
        if h:
            assert all(x <= y for x, y in zip(row, rows[h - 1]))
    print("Changed marks", r, "head minimum 0, maximum cost:", rows[0][-1])
rank_two = caps["rank_two"]
assert len(rank_two) == 57 and rank_two == sorted(rank_two)
assert not any(rank_two[:16]) and rank_two[-1] <= 252
print("Rank two maximum:", rank_two[-1])
print("SHA-256", sha256(data).hexdigest())
