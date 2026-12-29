"""Exhaust an extra dimension without running the full fitter at each split.

Enumerate every valid control set and every eligible prime, including
ties between greedy packing records. Separately test whether either
single coordinate could work for every compatible control set.
"""
import json
from check_nested import monotone_tables
from repair_learner import bits, subsets, repair_pools


def exhaust(n=5):
    mask = (1 << n)-1
    words = range(1 << n)
    families = []
    for c in words:
        controls = tuple(subsets(c))
        pairs = [(i, j) for i, x in enumerate(controls)
                 for j, z in enumerate(controls) if x != z and not (x & ~z)]
        rows = [tuple(x | y for y in subsets(mask ^ c)) for x in controls]
        families.append((c, pairs, rows))
    tests = promised = eligible = tables = no_singleton = 0
    for v in monotone_tables(n):
        tables += 1
        if v[0] == v[-1]:
            promised += len(families)
            continue
        asks = v.__getitem__
        choices = [pool for p in words if v[p] and all(not v[p ^ i] for i in bits(p))
                   for pool in repair_pools(asks, mask, p)]
        common = mask
        for c, pairs, rows in families:
            # Monotonicity makes equal weights equivalent to equal functions
            # on comparable controller words.
            counts = [sum(map(asks, row)) for row in rows]
            full = len(rows[0])
            if any(counts[i] and counts[j] < full and counts[i] != counts[j]
                   for i, j in pairs):
                continue
            promised += 1
            if v[mask ^ c] or not v[c]:
                continue
            eligible += 1
            common &= c
            for pool in choices:
                assert 1 <= len(pool) <= 2 and all(pool)
                assert any(x & ~c == 0 for x in pool)
                tests += 1
        if not common:
            no_singleton += 1
    assert tables == 7581 and no_singleton > 0
    return dict(tables=tables, admissible=promised, with_endpoints=eligible,
                all_pool_checks=tests, no_universal_position=no_singleton)


if __name__ == "__main__":
    print(json.dumps(exhaust(), sort_keys=True, indent=2))
