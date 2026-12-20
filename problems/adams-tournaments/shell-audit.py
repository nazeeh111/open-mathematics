"""Additional checks from the independent certificate review.

They count cycles from all possible starts at order 14, count pivot
gaps at orders 18 and 27 and test both candidate heads of the
discriminating profile on all 65,536 inputs each.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions")
here = Path(__file__).resolve().parent


def fourteen():
    lines = (here / "shell-direct.txt").read_text().splitlines()
    h = (1, 1, 1, 7, 11, 14)
    o = [2, 4, 9, 3]
    n = 14
    g = (
        [
            r + sum(1 << (5 + j) for j, c in enumerate(h) if c >> i & 1)
            for i, r in enumerate(o)
        ]
        + [15]
        + [
            (31 ^ (h[i] if i < 6 else 0))
            | sum(1 << (5 + (i + d) % 9) for d in (1, 2, 4, 6))
            for i in range(9)
        ]
    )
    assert list(map(int, lines[0].split()[3:])) == g
    assert all((g[i] >> j ^ g[j] >> i) & 1 for i, j in combinations(range(n), 2))
    assert all(not r >> i & 1 and r.bit_length() <= n for i, r in enumerate(g))
    N = 1 << n
    neighbors = [{j for j in range(n) if g[i] >> j & 1} for i in range(n)]
    assert all(
        any(v in neighbors[z] for z in neighbors[u])
        for u in range(n)
        for v in neighbors[u]
    )
    assert set(range(5, 11)) == set.union(*neighbors[:4]) - set(range(5))
    # Check decomposability, minimum directed cut with both shores large, vertex connectivity.
    cut = 1000
    conn = n
    allv = set(range(n))
    for s in range(1, N - 1):
        A = {i for i in allv if s >> i & 1}
        R = allv - A
        if len(A) >= 2:
            assert any(0 < len(neighbors[i] & A) < len(A) for i in R)
        reach = set().union(*(neighbors[i] & R for i in A))
        if reach < R:
            conn = min(conn, len(reach))
        if 3 <= len(A) <= n - 3:
            cut = min(cut, sum(len(neighbors[i] & R) for i in A))
    print("prime with all shortcuts", "connectivity", conn, "cut", cut, flush=True)
    assert (conn, cut) == (4, 9)
    # Count every simple closed walk with its distinguished start, divide by length.
    P = [[0] * n for _ in range(n)]
    closed = Counter()
    for root in range(n):
        layer = {(1 << root, root): 1}
        for size in range(1, n + 1):
            nxt = Counter()
            for (mask, u), k in layer.items():
                P[root][u] += k
                if g[u] >> root & 1:
                    closed[size] += k
                for v in neighbors[u]:
                    if not mask >> v & 1:
                        nxt[mask | (1 << v), v] += k
            layer = nxt
    assert all(k >= 3 and c % k == 0 for k, c in closed.items())
    cycles = sum(c // k for k, c in closed.items())
    print("cycles by length", [(k, c // k) for k, c in sorted(closed.items())])
    print("total", cycles)
    assert cycles == int(lines[0].split()[1])
    seen = set()
    neg = 0
    for line in lines[1:-1]:
        i, j, after = map(int, line.split())
        assert (i, j) not in seen and j in neighbors[i]
        seen.add((i, j))
        assert cycles + P[i][j] - P[j][i] - 1 == after
        if i == 4:
            print("head", j, "forward", P[i][j], "back", P[j][i], "after", after)
        neg += int(after < cycles)
    assert len(seen) == 91 and neg == int(lines[-1].split()[1])
    print(len(seen), "reversals,", neg, "decreasing")


def basins():
    def test_tournament(g):
        n = len(g)
        assert all(0 <= r < 1 << n and not r >> i & 1 for i, r in enumerate(g))
        assert all((g[i] >> j ^ g[j] >> i) & 1 for i, j in combinations(range(n), 2))

    def tournament(n):
        lines = (
            (
                here
                / ("score-basin-W.txt" if n == 18 else "score-basin-harden-check.txt")
            )
            .read_text()
            .splitlines()
        )
        g = list(map(int, lines[int(n == 18)].split()[1:]))
        base = int(lines[int(n == 27)].split()[-1])
        assert len(g) == n
        test_tournament(g)

        def rot(i):
            return i // 3 * 3 + (i + 1) % 3

        assert all(
            g[i] >> j & 1 == g[rot(i)] >> rot(j) & 1 for i in range(n) for j in range(n)
        )
        delta = {}
        rows = (
            lines[2:]
            if n == 18
            else (here / "score-basin-harden-all.txt").read_text().splitlines()
        )
        for line in rows:
            if not line[0].isdigit():
                continue
            i, j, *values, d = map(int, line.split())
            assert d == (values[0] - base if n == 18 else values[0] - values[1] - 1)
            for _ in range(3):
                assert (i, j) not in delta and g[i] >> j & 1
                delta[i, j] = d
                i, j = rot(i), rot(j)
        assert len(delta) == n * (n - 1) // 2
        return g, base, delta

    pivots = [0, 1, 2]
    orders = [
        (min(s),) + p
        for k in [1, 2, 3]
        for s in combinations(pivots, k)
        for p in permutations(s[1:])
    ]

    @cache
    def block(rows):
        # Vertices 0,1,2 are the pivots and the rest comprise this one block.
        # Every path takes a subset and an ordering, with no pivot inside.
        labels = range(3, len(rows))
        paths = []
        internal = 0
        for l in range(1, len(labels) + 1):
            for p in permutations(labels, l):
                if all(rows[u] >> v & 1 for u, v in zip(p, p[1:])):
                    paths.append((sum(1 << i for i in p), p[0], p[-1]))
                    if l >= 3 and p[0] == min(p) and rows[p[-1]] >> p[0] & 1:
                        internal += 1

        def options(order):
            # Assign disjoint paths to the successive gaps in a fixed pivot cycle.
            table = Counter()

            def rec(s, used, fill, need, ok):
                if s == len(order):
                    table[fill, need, ok] += 1
                    return
                rec(s + 1, used, fill, need, ok)
                i, j = order[s], order[(s + 1) % len(order)]
                for mask, a, b in paths:
                    if used & mask:
                        continue
                    rec(
                        s + 1,
                        used | mask,
                        fill | 1 << s,
                        need | (int(not rows[i] >> a & 1) << s),
                        ok | ((rows[b] >> j & 1) << s),
                    )

            rec(0, 0, 0, 0, 0)
            return list(table.items())

        return internal, {o: options(o) for o in orders}

    def total(g, blocks):
        for i, L in enumerate(blocks):
            for R in blocks[i + 1 :]:
                assert all(g[u] >> v & 1 for u in L for v in R)
        data = []
        for L in blocks:
            labels = pivots + L
            rows = tuple(
                sum(
                    1 << j
                    for j, v in enumerate(labels)
                    if (g[u] >> v & 1) and (u >= 3 or v >= 3)
                )
                for u in labels
            )
            data.append(block(rows))
        ans = sum(b for b, _ in data)
        # After a block, done marks gaps that already contain a vertex,
        # and end marks gaps whose current last vertex beats the next pivot.
        # An occupied gap continues automatically into any later block.
        for order in orders:
            states = Counter({(0, 0): 1})
            for _, t in data:
                new = Counter()
                for (done, end), a in states.items():
                    for (fill, need, ok), b in t[order]:
                        if need & ~done:
                            continue
                        new[done | fill, (end & ~fill) | ok] += a * b
                states = new
            direct = sum(
                (g[u] >> v & 1) << s
                for s, (u, v) in enumerate(zip(order, order[1:] + order[:1]))
            )
            ans += sum(
                c
                for (done, end), c in states.items()
                if (end | (direct & ~done)) == (1 << len(order)) - 1
            )
        return ans

    assert {x for block_order in orders for x in block_order} == set(pivots)
    for n in (18, 27):
        raw, base, delta = tournament(n)
        blocks = (
            [list(range(i, i + 3)) for i in range(3, n, 3)]
            if n == 18
            else [list(range(3, 9))]
            + [list(range(i, i + 3)) for i in range(9, 21, 3)]
            + [list(range(21, 27))]
        )
        for dual in (0, 1):
            g = (
                raw
                if not dual
                else [r ^ ((1 << n) - 1) ^ (1 << i) for i, r in enumerate(raw)]
            )
            test_tournament(g)
            if dual:
                blocks.reverse()
            count = total(g, blocks)
            assert count == base
            print("base", n, dual, count, flush=True)
            arcs = {(u, v) for u in pivots for v in pivots if g[u] >> v & 1}
            for x, row in enumerate(g):
                if row.bit_count() != min(map(int.bit_count, g)):
                    continue
                O = {i for i in range(n) if row >> i & 1}
                B = {b for u in O for b in range(n) if g[u] >> b & 1} - O - {x}
                source = [
                    u for u in sorted(O) if all(u == v or g[u] >> v & 1 for v in O)
                ]
                internal = [
                    (u, v)
                    for u in sorted(O)
                    for v in sorted(O)
                    if g[u] >> v & 1 and not g[u] & ~(g[v] | 1 << v) and g[v] & ~g[u]
                ]
                if n == 18:
                    assert (
                        len(O) == 3
                        and len(source) == 1
                        and len(B) == (14 if dual else 11)
                    )
                else:
                    assert (
                        len(O) == 4
                        and len(B) == (22 if dual else 18)
                        and not source
                        and not internal
                    )
                print(
                    "tail",
                    x,
                    "O",
                    sorted(O),
                    "B",
                    len(B),
                    "source",
                    source,
                    "internal",
                    internal,
                )
                arcs.update((x, v) for v in O)
            for i, j in sorted(arcs):
                flipped = g[:]
                flipped[i] ^= 1 << j
                flipped[j] ^= 1 << i
                after = total(flipped, blocks)
                d = after - count
                assert d == delta[(j, i) if dual else (i, j)]
                assert d > 0 if i < 3 and j < 3 else d < 0
                print("arc", i, j, "after", after, "delta", d)
            print("checked", len(arcs), "flips", flush=True)
    print("all base totals and displayed reversals match")


def boolean_control():
    @cache
    def words(t, k, y):
        # Enumerate permutations of every subset of labels other than the endpoints.
        o = ((2, 4, 9, 3), (10, 12, 9, 0))[k]
        inside = sorted(set(range(t + 5)) - {4, y})
        pool = defaultdict(Counter)
        for l in range(len(inside) + 1):
            for w in permutations(inside, l):
                for sign, start, end in ((1, 4, y), (-1, y, 4)):
                    yes = no = used = 0
                    m = frozenset(
                        (v - 5, u - 5) for v, u in zip(w, w[1:]) if v >= 5 and u >= 5
                    )
                    for i, j in zip((start,) + w, w + (end,)):
                        if (
                            i == 4
                            and j >= 5
                            or i < 4
                            and (j == 4 or j < 4 and not o[i] >> j & 1)
                        ):
                            break
                        if i >= 5:
                            used |= 1 << (i - 5)
                        if i < 4 and j >= 5:
                            yes |= 1 << (4 * (j - 5) + i)
                        if j < 4 and i >= 5:
                            no |= 1 << (4 * (i - 5) + j)
                    else:
                        pool[m][yes, no, used] += sign
        return pool

    def poly(k, h, y):
        t = len(h)
        z = sum(e << (4 * i) for i, e in enumerate(h))
        p = [Counter() for _ in range(1 << t)]
        for term, vals in words(t, k, y).items():
            for (yes, no, used), sgn in vals.items():
                if yes & ~z:
                    continue
                # Superset of missing B to O edges, subset of labels used.
                for a in range(1 << t):
                    if a & ~used:
                        continue
                    if no & z & sum(15 << (i * 4) for i in range(t) if not a >> i & 1):
                        continue
                    p[a][term] += sgn
        return p

    def report(tag, k, h, y, a, q):
        print(
            tag,
            k,
            h,
            "head",
            y,
            "active mask",
            a,
            "empty",
            q[frozenset()],
            "all",
            sum(q.values()),
            "positive",
            sum(v for v in q.values() if v > 0),
            "negative",
            sum(-v for v in q.values() if v < 0),
            flush=True,
        )

    h = [1, 7, 10, 15]
    k = 0
    arcs = {e: i for i, e in enumerate(permutations(range(4), 2))}
    for y in (3, 1):
        print("head", y)
        bad = 0
        for a, q in enumerate(poly(k, h, y)):
            inputs = [0] * 4096
            for m, value in q.items():
                inputs[sum(1 << arcs[e] for e in m)] += value
            # Subset zeta transform evaluates every Boolean input.
            for j in range(12):
                mask = 1 << j
                for f in range(4096):
                    if f & mask:
                        inputs[f] += inputs[f ^ mask]
            if y == 3:
                assert max(inputs) <= 0
            bad += sum(d > 0 for d in inputs)
            print(
                "active",
                a,
                "min",
                min(inputs),
                "max",
                max(inputs),
                "first maximizer",
                inputs.index(max(inputs)),
                "violations",
                sum(d > 0 for d in inputs),
                "constant",
                inputs[0],
                "complete",
                inputs[-1],
            )
            if a == 14:
                report("control", k, h, y, a, q)
                if y == 1:
                    assert all(
                        v <= sum(-w for n, w in q.items() if n <= m and w < 0)
                        for m, v in q.items()
                        if v > 0
                    )
                    assert inputs[-1] == 18
                # Independently count the actual path words with all B-to-B arcs allowed.
                mat = [
                    {u for u in range(4) if r >> u & 1}
                    | {i + 5 for i, c in enumerate(h) if c >> v & 1}
                    for v, r in enumerate([2, 4, 9, 3])
                ] + [set(range(4))]
                mat.extend(
                    set(range(5, 9)) - {5 + i}
                    | {4}
                    | {j for j in range(4) if a >> i & 1 or not c >> j & 1}
                    for i, c in enumerate(h)
                )
                mandatory = {5 + i for i in range(4) if a >> i & 1}

                def count(i, j):
                    def walk(v, unused):
                        if v == j:
                            return int(not (mandatory & unused))
                        return sum(walk(u, unused - {u}) for u in mat[v] & unused)

                    return walk(i, set(range(9)) - {i})

                z = count(4, y), count(y, 4)
                assert z[0] - z[1] == inputs[-1]
                print("complete paths", z)

        assert bad == (0 if y == 3 else 5)


if __name__ == "__main__":
    boolean_control()
    fourteen()
    basins()
