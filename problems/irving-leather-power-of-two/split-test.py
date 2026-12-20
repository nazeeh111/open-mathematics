#!/usr/bin/env python3
"""Small independent tests for the full-layer bound. Python 3.10+, no packages."""
from hashlib import sha256
from itertools import permutations
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

HERE = Path(__file__).resolve().parent
TRADES = [(2, 5, 4), (1, 0, 7), (4, 3, 5), (2, 7, 0)]


def subset(mask, inside):
    return mask & ~inside == 0


def row_check():
    """Read all logs with integer arithmetic, including the final tie bound."""
    main = (HERE / "split-layers.txt").read_text().splitlines()
    audit = (HERE / "split-audit.txt").read_text().splitlines()
    short = (HERE / "split-short.txt").read_text().splitlines()
    pivot = next(i for i, x in enumerate(short) if x.startswith('short test'))
    assert main[:pivot] == short[:pivot] and main[pivot].startswith('from 14')
    assert short[pivot] == "short test starts with 4 eligible states"
    wanted = [(13, 11, 4, 194227, 3, 4, 1), (12, 22, 6, 194227, 3, 5, 1),
              (11, 15, 8565, 187491, 0, 0, 0)]
    for j, (t, raw, tries, high, states, forms, mixed) in enumerate(wanted, 1):
        assert short[pivot+j] == (f"from {t:2d} raw {raw} scores {tries} peak {high} "
                                  f"ties 0 states {states} forms {forms} mixed {mixed}")
    assert short[pivot+4:] == ["from  1 raw 0 peak 0 ties 0 mixed 0"]
    assert main[:9] == audit[:9]
    e = sum(int(r.split()[2]) for r in main[:9])
    assert e == 1254030
    assert "used shapes 388 actions 35387895" in main
    assert audit[-2:] == ["actions 35387895 accepted 33689827 shorter 10136778 empty 26858048",
                          "map and transition audit passed"]
    tab = [line.split() for line in main if " states " in line and " best " in line]
    assert [int(r[0]) for r in tab] == list(range(2, 15))
    assert max(int(v) for r in tab for v in r[6:9]) == 194227 < 195472
    assert max(sum(map(int, r[2:5])) for r in tab) == 15825
    assert sum(int(r[-3]) for r in tab[:-1]) == 4873320342
    assert sum(int(r[-1]) for r in tab[:-1]) == 1537843691
    back = [line.split() for line in main if line.startswith("from")]
    assert [int(r[1]) for r in back] == list(range(14, 0, -1))
    assert back[-1][4:] == ["peak", "195472", "ties", "315", "mixed", "0"]
    r = int(back[-1][3])
    assert e*r < 2**64
    print("maps", e, "expanded forms before the final check", r, "product", e*r)
    assert max(int(v) for r in tab[:-1] for v in r[6:9]) == 169768 < 190112
    print("transition counts, state counts and final rows verified at both thresholds")


def scatter(names):
    """Return every union of whole parts of a partition."""
    masks = [0]
    for group in names:
        v = sum(1 << i for i in group)
        masks.extend([s | v for s in masks])
    return masks


def interfaces():
    """Exact enumeration and relaxed transfer on a diagram with two ties."""
    columns = [(1, 4), (4, 5), (5, 6), (6, 7), (7, 3), (0, 0, 1), (2, 2, 3)]
    rows = [tuple(j for j, col in enumerate(columns) if i in col) for i in range(8)]
    assert all(sum(col.count(i) for col in columns) == 2 for i in range(8))
    allowed = scatter([(0, 1), (2, 3), (4,), (5,), (6,), (7,)])
    # With the middle set fixed the two end sets are independent.
    exact = relaxed = 0
    for mid in range(128):
        demand = sum(1 << i for i in range(8) if any(mid >> j & 1 for j in rows[i]))
        left = sum(subset(demand, s) for s in allowed)
        right = sum(all(not (s >> i & 1) or all(mid >> j & 1 for j in rows[i])
                        for i in range(8)) for s in allowed)
        exact += left*right
        for pair in (3, 12):
            if pair & demand:
                demand |= pair
        relaxed += 2**(8-demand.bit_count())*right
    assert (exact, relaxed) == (1458, 2594)
    print("two ties, exact", exact, "relaxed", relaxed)


def latin(n, trades):
    """Return the ordered round bijections, possibly with intercalate trades."""
    r = [[i ^ t for i in range(n)] for t in range(n)]
    for a, b, i in trades:
        j = i ^ a ^ b
        assert r[a][i] == r[b][j] and r[a][j] == r[b][i]
        for m in (i, j):
            r[a][m], r[b][m] = r[b][m], r[a][m]
    assert all(sorted(row) == list(range(n)) for square in (r, zip(*r)) for row in square)
    return r


def sectors(a, b):
    """Cycles on men, computed from consecutive matchings."""
    used = set()
    for i in range(len(a)):
        if i not in used:
            s = []
            while i not in used:
                used.add(i)
                s.append(i)
                i = a.index(b[i])
            assert i == s[0] and len(s) > 1
            yield s


def check_profile(n, trades, expected, shorten=False):
    r = latin(n, trades)
    missing = r.pop() if shorten else None
    agents = range(n)
    men = [list(row) for row in zip(*r)]
    women = [[row.index(j) for row in reversed(r)] for j in agents]
    if shorten:
        for i, j in enumerate(missing):
            men[i].append(j)
            women[j].append(i)
    for row in men+women:
        assert sorted(row) == list(agents)
    # These use the two ranking arrays, without a layer or cycle test.
    ask = [[sum(1 << (i*n+h) for h in men[i][:men[i].index(j)])
            for j in agents] for i in agents]
    accept = [[sum(1 << (h*n+j) for h in women[j][:women[j].index(i)])
               for j in agents] for i in agents]

    def stable(perm):
        left = right = 0
        for i, j in enumerate(perm):
            left |= ask[i][j]
            right |= accept[i][j]
        return left & right == 0

    # Enumerate decreasing sequences of invariant sets directly on the men.
    layers = [list(sectors(a, b)) for a, b in zip(r, r[1:])]
    odd = [t for t, parts in enumerate(layers, 1) if any(len(g) % 2 for g in parts)]
    assert bool(odd) == bool(trades)
    seen = set()
    s = [0]*n

    def walk(t, available):
        mu = bytes(men[i][s[i]] for i in agents)
        assert mu not in seen and len(set(mu)) == n and stable(mu)
        seen.add(mu)
        if t == len(r):
            return
        candidates = [g for g in layers[t-1] if all(i in available for i in g)]
        for mask in range(1, 1 << len(candidates)):
            used = {i for k, g in enumerate(candidates) if mask >> k & 1 for i in g}
            for i in used:
                s[i] += 1
            walk(t+1, used)
            for i in used:
                s[i] -= 1

    walk(1, set(agents))
    assert len(seen) == expected
    if n == 8:
        assert {bytes(p) for p in permutations(agents) if stable(p)} == seen
    # Count a second time in the reverse order by summing over submasks.
    smaller = {0: 1}
    for parts in reversed(layers):
        smaller = {m: sum(c for b, c in smaller.items() if subset(b, m))
                   for m in scatter(parts)}
    assert sum(smaller.values()) == len(seen)
    digest = sha256(b"".join(sorted(seen))).hexdigest()
    if shorten:
        assert all(missing[i] not in {p[i] for p in seen} for i in agents)
        # Enumerate directly without consulting the cycles.
        other = set()
        assigned = [-1]*n
        # Use lists directly for the independent search. Check every local
        # exclusion against the masks, including the omitted partners.
        def choices(i, a, j):
            eligible = 0
            for b in agents:
                blocked = ((men[i].index(b) < men[i].index(a)
                            and women[b].index(i) < women[b].index(j))
                           or (men[j].index(a) < men[j].index(b)
                               and women[a].index(j) < women[a].index(i)))
                assert blocked == bool((ask[i][a] & accept[j][b])
                                       or (ask[j][b] & accept[i][a]))
                if a != b and not blocked:
                    eligible |= 1 << b
            return eligible
        compatible = [[[choices(i, a, j) for j in agents] for a in agents]
                      for i in agents]

        def visit(free, admissible):
            if not free:
                assert stable(assigned)
                assert len(set(assigned)) == n and bytes(assigned) not in other
                other.add(bytes(assigned))
                return
            i = min(free, key=lambda j: admissible[j].bit_count())
            remaining = free-{i}
            t = admissible[i]
            while t:
                a = (t & -t).bit_length()-1
                t &= t-1
                assigned[i] = a
                progress = admissible[:]
                for j in remaining:
                    progress[j] &= compatible[i][a][j]
                visit(remaining, progress)
        visit(set(agents), [(1 << n)-1]*n)
        assert other == seen
        print("one missing partner on each line, layers", len(layers))
    if n == 16 and not trades and not shorten:
        assert digest in (HERE / "rounds-check.txt").read_text()
    print("order", n, "odd layers", odd, "stable", len(seen), "SHA-256", digest)


if __name__ == "__main__":
    row_check()
    interfaces()
    check_profile(8, TRADES, 119)
    check_profile(16, TRADES, 113900)
    check_profile(16, [], 195472)
    check_profile(16, [], 170737, True)
