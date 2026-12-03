"""Merge the three bounded searches and verify every braid history is saturated."""
from pathlib import Path
import sys

sources = sys.argv[1:]
assert len(sources) == 3
combined = set()
for name, expected in zip(sources, (102, 42, 860)):
    records = Path(name).read_text().splitlines()
    assert len(records) == len(set(records)) == expected
    for line in records:
        kind, length, *tokens = line.split()
        supports = tuple(map(int, tokens))
        assert kind == 'history' and len(supports) == int(length) == 28
        partners = list(range(8))
        seen = [{m} for m in range(8)]
        for mask in supports:
            assert 0 < mask < 256
            a, b = (i for i in range(8) if mask >> i & 1)
            partners[a], partners[b] = partners[b], partners[a]
            seen[a].add(partners[a]); seen[b].add(partners[b])
        assert all(len(women) == 8 for women in seen)
        combined.add(supports)
    print(name, 'records', len(records), 'cumulative', len(combined), file=sys.stderr)
for moves in sorted(combined):
    print('history',len(moves),*moves)
