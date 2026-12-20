#!/usr/bin/env python3
"""Independent rectangular assignment and outer-pattern tests. Python 3.10+."""
from fractions import Fraction
from functools import cache
from itertools import permutations, combinations
from math import prod
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Assertions are required.")

tests = run_path(str(Path(__file__).with_name("group-profiles.py")))
count, stream, xor, benchmark = (tests[k] for k in ("count", "Stream", "witness", "benchmark"))
N, A, K = 268, 71824, 51824
labels = range(8)
ALL = 255


def visits():
    """All chronological words of swaps on four wires."""
    orders = set()
    census = [0]*7

    def advance(state, seen, word):
        census[len(word)] += 1
        if len(word) == 6:
            assert all(set(a).isdisjoint(b) for a, b in zip(word[::2], word[1::2]))
            assert set(word[:2]) == set(word[4:])
            orders.add(tuple(frozenset(word[i:i+2]) for i in (0, 2, 4)))
        for i, j in combinations(range(4), 2):
            if (i, state[j]) in seen or (j, state[i]) in seen:
                continue
            u = state.copy()
            u[i], u[j] = u[j], u[i]
            advance(u, seen | {(i, u[i]), (j, u[j])}, word+[(i, j)])

    advance(list(range(4)), set(enumerate(range(4))), [])
    assert census[6] == 48 and len(orders) == 6
    print("four-group swap prefixes", *census, "six-step round orders", len(orders))
    r = Fraction(195472, A)
    assert max(d*r*r+s*r for d in range(3) for s in range(6-2*d)) == 2*r*r+r
    assert A**2*(2*r*r+r) < benchmark(32)[0]-benchmark(32)[1]
    x = r-1
    assert N**8*(1+28*x+114*x**2+100*x**3+25*x**4) == benchmark(64)[0]
    assert N**8*14 > benchmark(64)[1]


def outer_cycles(m):
    # Exactly two group matchings. A defect from either of them propagates
    # around the cycle. The remainder of each list comes last on both sides.
    def order(a, b):
        return [a, b]+[j for j in range(m) if j not in (a, b)]
    return ([order(i, (i+1) % m) for i in range(m)],
            [order((j-1) % m, j) for j in range(m)])


def prefix(m):
    p, q = xor(m, 0)
    for row in q:
        row.append(row.pop(0))
    return p, q


def patterns(Q):
    men, women = Q
    m = len(men)
    stable = tests["rank_order"](Q)[-1]
    all_stable = [u for u in permutations(range(m)) if stable(u)]
    assert len(all_stable) == count(Q)[0]
    for u in all_stable:
        owner = [u.index(j) for j in range(m)]
        for v in all_stable:
            if any(r.index(u[i]) > r.index(v[i]) for i, r in enumerate(men)):
                continue
            if any(women[j].index(i) < women[j].index(owner[j])
                   for i, r in enumerate(men) for j in r[:r.index(v[i])]):
                continue
            seen, factors = set(), []
            for i in range(m):
                if i in seen:
                    continue
                cycle = []
                while i not in seen:
                    seen.add(i)
                    cycle.append((i, u[i], v[i]))
                    i = owner[v[i]]
                factors.append(tuple(cycle))
            yield factors


def make_cells(m, style, seed):
    rng = stream(seed)
    cells = {}
    for i in range(m):
        for j in range(m):
            if style == "raw":
                x, y = ([rng.perm(labels) for _ in labels] for _ in range(2))
            elif style == "distinct":
                x, y = ([rng.perm(labels) for _ in labels] for _ in range(2))
                for side in (x, y):
                    for first, row in zip(rng.perm(labels), side):
                        row.remove(first)
                        row.insert(0, first)
            else:
                x, y = xor(8, 0)
            cells[i, j] = (tuple(map(tuple, x)), tuple(map(tuple, y)))
    return cells


def inflate(Q, cells):
    men, women = Q
    p, q = [], []
    for i, r in enumerate(men):
        for a in labels:
            p.append([8*j+b for j in r for b in cells[i, j][0][a]])
    for j, r in enumerate(women):
        for b in labels:
            q.append([8*i+a for i in r for a in cells[i, j][1][b]])
    return p, q


@cache
def rectangles(short, long):
    """Return (matched set, count) for every subset of the short side.

    For each input, first determine the output by proposals. Then enumerate
    directly on that output, testing both internal blocks and unmatched people.
    """
    table = []
    for mask in range(256):
        use = [i for i in labels if mask >> i & 1]
        free = use.copy()
        holder = [-1]*8
        j = [0]*8
        while free:
            i = free.pop()
            a = short[i][j[i]]
            j[i] += 1
            b = holder[a]
            if b == -1 or long[a].index(i) < long[a].index(b):
                holder[a] = i
                if b >= 0:
                    free.append(b)
            else:
                free.append(i)
        output = sum(1 << i for i in labels if holder[i] >= 0)
        choices = {}
        for i in use:
            choices[i] = []
            for a in short[i]:
                if holder[a] < 0:
                    break
                choices[i].append(a)
        active = sorted(use, key=lambda i: len(choices[i]))
        pairs = []

        def branch():
            if len(pairs) == len(use):
                return 1
            i = active[len(pairs)]
            answer = 0
            for a in choices[i]:
                for t, b in pairs:
                    if (b == a or
                        (short[i].index(b) < short[i].index(a)
                         and long[b].index(i) < long[b].index(t)) or
                        (short[t].index(a) < short[t].index(b)
                         and long[a].index(t) < long[a].index(i))):
                        break
                else:
                    pairs.append((i, a))
                    answer += branch()
                    pairs.pop()
            return answer

        z = branch()
        assert 0 < z <= [1, 1, 2, 3, 10, 20, 48, 96, 268][len(use)]
        table.append((output, z))
    assert table[255][1] == count((short, long))[0]
    return table


def audit_cycle(term, cells, distinct, check_copies):
    """Enumerate all compatible closed choices of rectangular sets."""
    a = len(term)
    rows = [(cells[i, j], cells[i, k]) for i, j, k in term]
    led = [rectangles(q, p) for (p, q), _ in rows]
    tail = [rectangles(p, q) for _, (p, q) in rows]
    p = prod(u[ALL][1] for u in led)
    q = prod(v[ALL][1] for v in tail)
    histories = []
    for start in range(1, ALL):
        mask = start
        path = []
        for u, v in zip(led, tail):
            m, left = u[mask]
            w, right = v[ALL ^ m]
            path.append((mask, m, ALL ^ w, left*right))
            assert mask.bit_count() == m.bit_count() == (ALL ^ w).bit_count()
            assert left*right <= 100
            mask = ALL ^ w
        if mask == start:
            histories.append(path)
    y = sum(prod(s[-1] for s in path) for path in histories)
    assert y*N**(a-2) <= 100**(a-2)*(195472*N**(a-2)-p-q)
    if distinct or a >= 3:
        assert 2*y <= 2*K*N**(a-2)+2*N**a-p-q
    for index, run in enumerate(zip(*histories)):
        start = [m[0] for m in run]
        assert len(start) == len(set(start))
        # Match the incidence columns of the sets to the leading women.
        def signature(col, i):
            return tuple((record[col] >> i) & 1 for record in run)
        data = [sorted(labels, key=lambda i: signature(col, i)) for col in range(3)]
        assert all([signature(col, i) for i in data[col]] ==
                   [signature(0, i) for i in data[0]] for col in (1, 2))
    # This also handles an empty set of mixed choices.
    for i, (first, last) in enumerate(rows):
        total = sum(path[i][3]**2 for path in histories)
        x, v = led[i][ALL][1], tail[i][ALL][1]
        assert total+x*x+v*v <= 195472
        if distinct:
            assert 2*(total-K) <= 2*A-x*x-v*v
        if not check_copies:
            continue
        def signature(col, j):
            return tuple((path[i][col] >> j) & 1 for path in histories)
        left = sorted(labels, key=lambda j: signature(0, j))
        right = sorted(labels, key=lambda j: signature(2, j))
        rename = dict(zip(right, left))
        p1, q1 = last
        p2 = [[rename[b] for b in row] for row in p1]
        q2 = [None]*8
        for b in labels:
            q2[rename[b]] = q1[b]
        copies = {(b, b): first for b in range(2)}
        copies.update({(b, b ^ 1): (p2, q2) for b in range(2)})
        actual = count(inflate(outer_cycles(2), copies))[0]
        assert x*x+v*v+total <= actual <= 195472
    return y


def assess(Q, style, name, seed=1824):
    m = len(Q[0])
    cells = make_cells(m, style, seed)
    true = count(inflate(Q, cells))[0]
    distinct = style != "raw"
    pure = {key: count(value)[0] for key, value in cells.items()}
    mixed = {}
    rows = 0
    total = 0
    score = Fraction()
    for factors in patterns(Q):
        rows += 1
        z = 1
        s = 0
        for cycle in factors:
            if len(cycle) == 1:
                i, j, k = cycle[0]
                assert j == k
                z *= pure[i, j]
            else:
                if cycle not in mixed:
                    mixed[cycle] = audit_cycle(cycle, cells, distinct, name == "cycle")
                z *= mixed[cycle]
                s += 1
        total += z
        score += Fraction(K, A)**s
    assert total == true
    if distinct or all(len(c) > 2 for c in mixed):
        assert total <= N**m * score
    if style == "xor" and all(len(c) == 2 for c in mixed):
        assert total == N**m * score
    if name == "cycle":
        assert rows == 3 and len(mixed) == 1
    if m == 4 and name != "binary":
        assert true <= 2*195472**2 + A*195472
    if m == 8 and distinct and name != "binary":
        assert true <= benchmark(64)[0] - 14*N**8
    print("groups", m, name, style, "patterns", rows, "cycles", len(mixed),
          "mixed sum", sum(mixed.values()), "total", total)


if __name__ == "__main__":
    visits()
    for m in (2, 3, 4, 5, 8):
        for style in ("xor", "raw", "distinct"):
            assess(outer_cycles(m), style, "cycle")
    for m in (4, 8):
        for style in ("xor", "raw", "distinct"):
            assess(prefix(m), style, "truncated")
        assess(xor(m, 0), "xor", "binary")
    print("all pattern checks passed")
