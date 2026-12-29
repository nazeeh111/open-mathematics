"""Independent bounded replay of chain certificates.

Build the two lists of grid boundaries from the adjacent maxima, then
use the literal rectangles, without using the reader's prefix formulas.
Run with Python assertions enabled.
"""

from collections import Counter
from itertools import product
from math import gcd
from random import Random

from audit_turns import check
from cyclic import Grid, verify_grids
from side_three import side_three

from chain_barrier import capacity, example
from chain_records import Move, Node, Reader, verify
from chain_reduction import compact, pure


def literal(a, b, program):
    earlier = []
    for node in program:
        W, H = node.width, node.height
        u, v = (b, a) if node.swap else (a, b)
        f = next(j for j in range(u) if (W - j * v) % u == 0)
        d = next(j for j in range(v) if (H - j * u) % v == 0)
        pairs = []
        for m in node.moves:
            P = max(0, (-m.u + v - 1) // v)
            Q = max(0, (-m.v + u - 1) // u)
            pairs.extend([(P, Q, m)] * m.copies)
        pairs.sort(key=lambda x: (-x[0], x[1]))
        l = len(pairs)
        P = [0] + [j for j, k, m in pairs] + [0]
        Q = [0] + [k for j, k, m in pairs] + [0]
        x = [max(P[i], P[i + 1]) for i in range(l + 1)]
        y = [max(Q[i], Q[i + 1]) for i in range(l + 1)]
        x[0] += ((W - v * f) // u - sum(m.u for _, _, m in pairs)) // v - sum(x)
        y[-1] += ((H - u * d) // v - sum(m.v for _, _, m in pairs)) // u - sum(y)
        p, z = [0], [0]
        for i, (_, __, m) in enumerate(pairs):
            p.append(p[-1] + (m.u + v * x[i]) * u)
            z.append(z[-1] + (m.v + u * y[i]) * v)
        q = [r + (f + j * u) * v for r, j in zip(p, x)]
        w = [r + (d + j * v) * u for r, j in zip(z, y)]
        assert q[-1] == W and w[-1] == H
        assert all(arr == sorted(arr) for arr in (p, q, z, w))
        out = []

        def grid(x0, y0, X, Y, c, r, W=W, H=H, out=out):
            assert 0 <= x0 <= X <= W and 0 <= y0 <= Y <= H
            assert (X - x0) % c == (Y - y0) % r == 0
            for j in range(y0, Y, r):
                for i in range(x0, X, c):
                    out.append(Grid(i, j, c, r, 1, 1))

        for i, (_, __, m) in enumerate(pairs):
            grid(p[i], z[i], q[i], w[i], v, u)
            grid(p[i], w[i], p[i + 1], H, u, v)
            grid(q[i], 0, q[i + 1], z[i + 1], u, v)
            if m.child >= 0:
                for t in earlier[m.child]:
                    out.append(
                        Grid(
                            min(p[i + 1], q[i]) + t.x,
                            min(z[i + 1], w[i]) + t.y,
                            t.w,
                            t.h,
                            1,
                            1,
                        )
                    )
        grid(p[-1], z[-1], q[-1], H, v, u)
        earlier.append(out)
    return earlier[-1]


def compare(a, b, program, stats):
    board = program[-1]
    raw = 3 * board.width + 2, 3 * board.height + 1, 3 * b, 3 * a
    expected = literal(a, b, program)
    reader = Reader(*raw, program)
    assert len(expected) == reader.count
    assert not verify(*raw, len(expected) + 1, program)
    if expected:
        assert verify(*raw, len(expected), program)
        check(*raw, len(expected), expected)
    for i, t in enumerate(expected):
        assert t == reader.tile_at(i), (program, i, t, reader.tile_at(i))
    stats["layouts"] += 1
    stats["tiles"] += reader.count


def size(a, b, f, d, steps):
    P = [max(0, -(m.u // b)) for m in steps]
    Q = [max(0, -(m.v // a)) for m in steps]
    R = sum((m.u + p * b) * m.copies for m, p in zip(steps, P)) + max(P, default=0) * b
    T = sum((m.v + q * a) * m.copies for m, q in zip(steps, Q)) + max(Q, default=0) * a
    return R * a + f * b, T * b + d * a


def random_chains(stats, draws=1000):
    rng = Random(551406)
    for test in range(draws):
        a, b = rng.choice(((2, 3), (3, 4), (3, 5), (4, 5), (2, 7)))
        f, d = rng.randrange(a), rng.randrange(b)
        steps = []
        for _ in range(rng.randint(1, 13)):
            if rng.randrange(2):
                x = (f * b + a - 1) // a + rng.randrange(3)
                y = d * a // b - rng.randrange(3 * a)
            else:
                x = f * b // a - rng.randrange(3 * b)
                y = (d * a + b - 1) // b + rng.randrange(3)
            steps.append(Move(x, y, rng.randint(1, 4)))
        W, H = size(a, b, f, d, steps)
        if not W or not H:
            continue
        node = Node(W, H, tuple(steps))
        base = Reader(W, H, a, b, (node,))
        short = compact(a, b, node)
        compressed = Reader(W, H, a, b, (short,))
        assert len(short.moves) <= 6 and compressed.count >= base.count
        stats["compressed"] += 1
        stats["strict improvements"] += compressed.count > base.count
        if base.count < 6000 and test % 8 == 0:
            compare(a, b, (node,), stats)
            compare(a, b, (short,), stats)
        if base.count and test % 7 == 0 and base.count < 1600:
            # Use the whole board as a child with two copies.
            f = (-W * pow(b, -1, a)) % a
            d = H * pow(a, -1, b) % b
            m = Move((W + f * b) // a, (d * a - H) // b, 2, 0)
            X, Y = size(a, b, f, d, (m,))
            parent = Node(X, Y, (m,))
            compare(a, b, (node, parent), stats)
            stats["child replays"] += 1


def pure_checks(stats):
    for a, b in product(range(2, 9), repeat=2):
        if gcd(a, b) != 1:
            continue
        for m, d, T in product(range(1, b), range(b), range(2 * a)):
            H = d * a + T * b
            if H == 0:
                continue
            node = pure(a, b, m, H)
            r = Reader(m * a, H, a, b, (node,))
            k = d * a // b
            want = (
                m * (k + T)
                if k <= T
                else m * (1 + d // ((T * b + a - 1) // a)) * T
                if T
                else 0
            )
            assert r.count == want
            stats["pure widths"] += 1
            if (a + b + m + d + T) % 11 == 0:
                compare(min(a, b), max(a, b), (node,), stats)


def barriers(stats):
    for d in range(2, 26):
        b = 3 * d + 1
        for J, r in product((1, 2, 3, 8), range(2, b - 1, 3)):
            W, H = 3 * J * b + 1, 3 * b + r
            n = capacity(d, J, r)
            other = side_three(W, H, 3, b)
            assert n == sum(g.columns * g.rows for g in other)
            for flag in (False, True):
                k = capacity(d, J, r, restricted=flag)
                grids = example(d, J, r, restricted=flag)
                assert verify_grids(W, H, 3, b, k, grids)
                check(2 * W + 1, 2 * H, 2 * b, 6, k, grids)
                stats["barrier witnesses"] += 1


if __name__ == "__main__":
    counts = Counter()
    random_chains(counts)
    print(dict(counts), flush=True)
    pure_checks(counts)
    barriers(counts)
    print(dict(counts), flush=True)
