"""Audit column trials against exhaustive row and column choices on small cubes."""

from collections import Counter, defaultdict
from itertools import combinations
from random import Random

from groups import bits, cube
from low_rank import Plan, trial, rank, join, clipped, low_rank
from check_switches import increasing


def mod_rank(m):
    # All matrices checked here have at most six rows or six columns.
    # Nonzero Boolean minors have magnitude <=6!<1009.
    assert min(len(m), len(m[0])) <= 6
    pivots = {}
    for row in m:
        a = list(row)
        for i in range(len(a)):
            x = a[i]
            if not x:
                continue
            if i in pivots:
                a = [(u - x*v) % 1009 for u, v in zip(a, pivots[i])]
            else:
                y = pow(x, -1, 1009)
                pivots[i] = [(u*y) % 1009 for u in a]
                break
    return len(pivots)


def supports(f, full):
    return sum(i for i in bits(full) if any(
        f[x] != f[x | i] for x in cube(full ^ i)))


def witnesses(f, full):
    # Group the independent witnesses by the actual inputs to the trial.
    cases = defaultdict(set)
    for u in cube(supports(f, full)):
        if not u:
            continue
        y = full ^ u
        r = mod_rank(tuple(tuple(f[x | z] for z in cube(y)) for x in cube(u)))
        found = False
        for cols in combinations(cube(y), r):
            if mod_rank(tuple(tuple(f[x | z] for z in cols) for x in cube(u))) < r:
                continue
            found = True
            b = 0
            for z in cols:
                b |= z ^ cols[0]
            normalized = tuple(z & b for z in cols)
            cases[full ^ b, normalized, u.bit_count(), r].add(u)
        assert found
    return cases


def census():
    stats = Counter()
    plans = {}
    for f in increasing(4):
        for table, full in [(f, 15), (tuple(f[x | 8] - f[x] for x in range(8)), 7)]:
            for inputs, required in witnesses(table, full).items():
                q, cols, w, r = inputs
                if (w, r) not in plans:
                    plans[w, r] = Plan(16, w, r, 4*r)
                out = trial(table.__getitem__, q, cols, plans[w, r], full, trace=stats)
                assert required <= out, (table, inputs, required, out)
                stats["column trials"] += 1
                stats["required inclusions"] += len(required)
    assert stats["required inclusions"] == 6283
    print("census", dict(sorted(stats.items())), flush=True)


def accuracy():
    cases = proper = 0
    for f in increasing(4):
        for u in cube(supports(f, 15)):
            if not u:
                continue
            xs, ys = tuple(cube(u)), tuple(cube(15 ^ u))
            columns = Counter(tuple(f[x | y] for x in xs) for y in ys)
            basis = []
            for col in sorted(columns, key=columns.get, reverse=True):
                if mod_rank(basis + [col]) <= len(basis):
                    continue
                basis.append(col)
                kept = {c for c in columns if mod_rank(basis + [c]) == len(basis)}
                g = tuple(int(bool(f[z]) and tuple(f[x | (z & ~u)] for x in xs) in kept)
                          for z in range(16))
                lost = sum(freq for c, freq in columns.items() if c not in kept)
                new_u = supports(g, 15) & u
                high = sum(i for i in bits(u)
                           if sum(f[z] != f[z ^ i] for z in range(16)) > lost * len(xs))
                assert high & ~new_u == 0
                rows = tuple(tuple(g[x | y] for y in cube(15 ^ new_u)) for x in cube(new_u))
                assert mod_rank(rows) == len(basis)
                cases += 1
                proper += int(lost > 0)
    print("column filtration", cases, "of which", proper, "discard nonzero mass")


def end_to_end():
    # Run the actual column distribution and frequency filter, not a
    # favorable trial chosen using the unknown block.
    tests = required = 0
    for f in increasing(3):
        good = supports(f, 7)
        found = low_rank(f.__getitem__, 7, 8, 3, 2, 2)
        want = set(cube(good))  # Every such cut has rank <= 2 on three bits.
        assert want <= found
        tests += 1
        required += len(want)
    print("all three-bit increasing tables", tests, "inclusions", required)


def audit_blocks():
    rng = Random(42607)
    counts = Counter()
    for r in (2, 3):
        for k in range(1, r+1):
            for _ in range(160):
                raw = [tuple(tuple(tuple(rng.randrange(2) for _ in range(r))
                                   for _ in range(k)) for _ in range(2))
                       for _ in range(6)]
                blocks = [join(*(clipped(m, k, r) for m in pair)) for pair in raw]
                def violation(which):
                    rows = tuple(row for j in which for row in blocks[j])
                    assert rank(rows) == mod_rank(rows)
                    return rank(rows) > k
                truth = violation(range(len(blocks)))
                shortest = next((d for d in range(1, k+2)
                                 if any(violation(choice) for choice in
                                        combinations(range(len(blocks)), d))), 0)
                assert truth == (shortest > 0)
                counts[shortest] += 1
    print("shortest whole-block witnesses (0 if absent)", dict(sorted(counts.items())))


if __name__ == "__main__":
    assert __debug__
    audit_blocks()
    accuracy()
    end_to_end()
    census()
