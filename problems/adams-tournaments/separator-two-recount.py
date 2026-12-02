"""Verify the marked two-cut fixture by direct simple-cycle counts."""
from triangle_drift import cycle_counts

rows = (254, 508, 1016, 112, 480, 448, 384, 776, 9, 379)
assert all(not (row >> v & 1) for v, row in enumerate(rows))
assert all(bool(rows[i] >> j & 1) != bool(rows[j] >> i & 1)
           for i in range(10) for j in range(i))
assert rows[0] & 254 == 254
for omit in range(10):
    keep = set(range(10)) - {omit}
    for root in keep:
        reached = {root}
        old = set()
        while old != reached:
            old = reached
            reached = old | {w for v in old for w in keep if rows[v] >> w & 1}
        assert reached == keep
original = sum(cycle_counts(rows))
assert original == 1035
print("original", original)
for u, v, expected in ((9, 0, 8), (2, 9, 30), (0, 2, -276), (8, 0, -774)):
    assert rows[u] >> v & 1
    changed = list(rows)
    changed[u] ^= 1 << v
    changed[v] ^= 1 << u
    delta = sum(cycle_counts(changed)) - original
    assert delta == expected
    print("edge", u, v, "change", delta)
