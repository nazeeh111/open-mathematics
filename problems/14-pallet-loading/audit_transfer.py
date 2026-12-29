"""Checks for the max-plus graphs in the displacement paper.

Run python3 -B audit_transfer.py in the pallet problem directory.

At width 2b with sides 3 and b = 8 or 11 the full graph uses true optima.
In the larger examples the graph replay uses grid values before Z and
the proved optimum thereafter. This tests the mechanism only. The early
grid values in those tests need not be optimal.
"""

from math import gcd


def exact_small_graphs():
    """Check integer weights and both state counts using known exact prefixes."""
    a, Q = 3, 2
    for b in (8, 11):
        # For X < b only horizontal tiles fit. Beyond b, a vertical band
        # attains the area count at X = b. All other residues use rows.
        T = b
        tau, r = divmod(T, a)
        states = tau // 2 * a + (r if tau % 2 == 0 else a)
        assert r == 2 and Q * r % a == 1
        stop = T + 5 * a + 1
        value = [Q * (X // a) + (X >= b and X % a == r) for X in range(stop)]
        assert value[b] == (Q * b) // a
        expected = [Q * X - a * v for X, v in enumerate(value)]
        assert all(expected[X] == Q * X % a + a * (X % a == r and X < T) for X in range(stop))

        def weight(i, j, cost):
            numerator = Q - cost + Q * i % a - Q * j % a
            assert numerator % a == 0
            return numerator // a

        edges = [(j, j + 1, 0) for j in range(states - 1)]
        edges.extend((w + a - 1, w, 0) for w in range(states - a + 1) if w % a in (0, 1))
        edges.append((states - 1, states - r, 1))
        terminal = {j: (Q * j % a - expected[j]) // a for j in range(states) if not j or j % a}
        layer = {0: 0}
        current = pos = 0
        for X in range(stop):
            best = max(v + terminal[j] for j, v in layer.items() if j in terminal)
            assert best == current == value[X]
            if pos < T:
                current += value[pos + 1] - value[pos]
                pos += 1
            else:
                current += value[T - a + 1] + Q - value[T]
                pos = T - a + 1
            next_layer = {}
            for i, j, c in edges:
                if i in layer:
                    v = layer[i] + weight(i, j, c)
                    next_layer[j] = max(next_layer.get(j, v), v)
            layer = next_layer
        print(
            "exact prefix and tail, width, a, b, deterministic, general, lengths:",
            Q * b,
            a,
            b,
            T + 1,
            states,
            stop,
        )


def matching_check():
    # Directly count complementary residues at every possible central cut.
    splits = 0
    for a in range(3, 18):
        for r in range(1, a):
            if gcd(r, a) != 1:
                continue
            for tau in range(2, 14):
                T = tau * a + r
                d = tau // 2 * a + (a if tau % 2 else r)
                left = [0] * a
                right = [(T - j) // a + 1 for j in range(a)]
                best = 0
                # Right occurrence numbers go from 0 up to T-j-1.
                for j in range(T):
                    left[j % a] += 1
                    right[(T - j) % a] -= 1
                    matches = sum(min(left[i], right[-i]) for i in range(a))
                    best = max(best, matches)
                    splits += 1
                assert T + 1 - best == d, (a, r, tau, d, best)
    print("complementary match splits", splits)


def replay(a, Q, T, Z):
    tau, r = divmod(T, a)
    assert (r * Q) % a == 1
    d = tau // 2 * a + (a if tau % 2 else r)
    assert d - a >= Z

    def E(i):
        if i < Z:
            return Q * (i % a)
        return Q * i % a + a * (i % a == r and i < T)

    # All the ordinary edges, every zero-cost closure and the cost-one edge.
    # The all-zero costs propagate by shifting the entire list one position.
    starts = [j for j in range(d - a + 1) if j % a in (0, 1)]
    closures = [(j + a - 1, j) for j in starts]
    inf = 10**9
    v = [0] + [inf] * (d - 1)
    term = [E(j) if j == 0 or j % a else inf for j in range(d)]
    for X in range(T + 2 * a + 1):
        best = min(map(int.__add__, v, term))
        assert best == E(X), (X, best, E(X))
        w = [inf] + v[:-1]
        for i, j in closures:
            w[j] = min(w[j], v[i])
        w[d - r] = min(w[d - r], v[d - 1] + 1)
        v = w
    print("grid prefix (not an optimum check), Q,a,T,states,lengths", Q, a, T, d, T + 2 * a + 1)


def inverse_examples():
    tested = 0
    for M in list(range(12, 32)) + [2**37]:
        h = M - 2
        x = 2 * M - 1
        a = 4 * M * M - 8 * M + 1
        t = 2 * M * M - 3 * M - 1
        b = x * a + pow(h, -1, a)
        phi = t * b % a
        Q = a + h * x
        T = (M * a + t) * b
        assert x * t == M * a + 1 and h * x + t == a and 2 * t > a
        assert 2 * (x // 3) >= M + 2 and x * phi < b and Q * phi % a == 1
        J = max(1, M - x // 3)
        Z = (J * a + a - 1) * b
        assert 2 * (Z + a) < T
        for val in range(2, a) if M < 100 else [2, 3, 10, a // 2, a - 1]:
            tp = val * t % a
            mp, e = divmod(x * tp, a)
            assert e == val and mp <= e * J and x * (tp * b % a) <= e * b
            tested += 1
    print("other residues in the inverse family", tested)


def examples():
    from audit_turns import check
    from classify import classify
    from cyclic import verify_grids

    from between import plan, verify

    full = 0
    for W, a, b, H, n in [
        (4233, 33, 83, 6690, 10338),
        (2349, 20, 81, 7189, 10423),
        (1184, 18, 37, 1462, 2598),
        (5621, 51, 77, 13886, 19875),
    ]:
        for j in (0, 1):
            args = W, H + a * j, a, b
            want = n + j * (1 + W // b)
            c = plan(*args)
            assert c.count == want and verify(*args, want, c)
            assert not verify(*args, want + 1, c)
            print(
                "layout",
                args,
                "optimum",
                want,
                "prior on area",
                classify(*args, want + 1 - j).result,
            )
            for i in (0, want // 2, want - 1):
                assert verify_grids(*args, 1, [c.tile_at(i)])
            if W in (4233, 2349):
                check(*args, want, [c.tile_at(i) for i in range(want)])
                full += want
    print("materialized tiles in paper examples", full)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to retain the checks.")
    exact_small_graphs()
    matching_check()
    inverse_examples()
    for m in range(4, 50):
        for d in range(m, m + 4):
            a, s = 4 * (m + 1), 2 * m + 1
            b = d * a + 1
            Q = a + s
            T = (m * a + s) * b
            J = (m + 1) // 3
            Z = max(2 * a - 1, J * a + s - 1) * b
            assert 2 * (Z + a) < T
            for t in range(1, a):
                M, e = divmod(s * t, a)
                if t < s:
                    assert 3 <= e and M <= J * e and s * t <= b
                elif t > s:
                    assert e >= a - t
            if m == 4 and d <= 5:
                replay(a, Q, T, Z)
    examples()
