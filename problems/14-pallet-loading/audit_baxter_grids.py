"""Independent finite geometry, packing, partition and price checks.

Use Python 3.10 or later. The heavier K=4 finite-array enumeration is
available separately via audit_baxter_orders.py.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, pairwise, permutations, product
from math import comb, gcd, prod
from random import Random

from baxter_grids import Plan, realize


def require(ok, *evidence):
    if not ok:
        raise ArithmeticError(evidence)


def corners(rectangles):
    q = Counter()
    for x, y, w, h in rectangles:
        q[x, y] += 1
        q[x + w, y + h] += 1
        q[x, y + h] -= 1
        q[x + w, y] -= 1
    return {p: t for p, t in q.items() if t}


def validate(S, arrays, holes):
    require(S.n * S.P + S.K * S.s * S.t == S.W * S.H)
    require(len(arrays) == S.count and len(holes) == S.K)
    require(sum(g.n for g in arrays) == S.n)
    for x, y, w, h, u, v in arrays:
        require((u, v) in ((S.a, S.b), (S.b, S.a)))
        require(0 <= x < x + w <= S.W and 0 <= y < y + h <= S.H and w % u == h % v == 0)
    for x, y, w, h in holes:
        require((w, h) == (S.s, S.t) and 0 < x < x + w < S.W and 0 < y < y + h < S.H)
    # Equal mixed differences imply equality of the indicator functions.
    require(
        corners([g[:4] for g in arrays] + list(holes)) == corners([(0, 0, S.W, S.H)])
    )


def hull_constraints(short, long, length):
    """Upper boundary of the convex hull of all fitting count pairs."""
    H = []
    for i in range(length // short + 1):
        j = (length - short * i) // long
        while len(H) > 1:
            p, q = H[-2:]
            if (q[0] - p[0]) * (j - q[1]) < (i - q[0]) * (q[1] - p[1]):
                break
            H.pop()
        H.append((i, j))
    for (x, y), (u, v) in pairwise(H):
        yield y - v, u - x, (y - v) * x + (u - x) * y
    yield 1, 0, H[-1][0]


def profile(S):
    bound = [(-1, 0, 0), (0, -1, 0)]
    for q, p, m in hull_constraints(S.a, S.b, S.W):
        bound.append((q * S.b, p * S.a, m * S.H))
    for q, p, m in hull_constraints(S.a, S.b, S.H):
        bound.append((p * S.a, q * S.b, m * S.W))
    best = Fraction(0)
    for (a, b, c), (r, s, t) in combinations(bound, 2):
        den = a * s - b * r
        if not den:
            continue
        x, y = Fraction(c * s - b * t, den), Fraction(a * t - c * r, den)
        if x + y <= best:
            continue
        if all(i * x + j * y <= k for i, j, k in bound):
            best = x + y
    return best


def indexed(S, rng, stat, positions=False):
    require(Plan.from_board(S.W, S.H, S.a, S.b) == S)
    G = [S.grid(i) for i in range(S.count)]
    H = [S.vacancy(i) for i in range(S.K)]
    validate(S, G, H)
    k = 0
    for j, g in enumerate(G):
        x, y, w, h, u, v = g
        n = (w // u) * (h // v)
        for z in range(n) if positions else {0, n - 1, rng.randrange(n)}:
            row, col = divmod(z, w // u)
            X, Y = x + col * u, y + row * v
            require(S.tile(k + z) == (X, Y, u, v))
            for i, t in ((X, Y), (X + u - 1, Y + v - 1)):
                require(S.locate(i, t) == (j, k + z))
            stat["indexed tiles"] += 1
        k += n
    require(k == S.n)
    for x, y, w, h in H:
        require(S.locate(x, y) is None and S.locate(x + w - 1, y + h - 1) is None)
    stat["indexed boards"] += 1


def direct_permutation(p):
    """Cubic forbidden-pattern test, independent of the dividing-line reader."""
    n = len(p)
    for i in range(1, n - 2):
        u, v = p[i], p[i + 1]
        for x in p[:i]:
            for y in p[i + 2 :]:
                if u < y < x < v or v < x < y < u:
                    return False
    return True


def expand(arrays):
    return tuple(
        sorted(
            (x + i, y + j, u, v)
            for x, y, w, h, u, v in arrays
            for i in range(0, w, u)
            for j in range(0, h, v)
        )
    )


def slots(S, p, cols, rows):
    X = Y = 0
    out = []
    corners_y = []
    for i, g in enumerate(p):
        X = 0
        D = S.D + rows[i] * S.P
        corners_y.append(Y + D - S.t)
        for j in range(len(p)):
            C = S.C + cols[j] * S.P
            if g == j:
                out.append((X, Y, C + S.s, D - S.t, S.a, S.b))
            else:
                x = X + S.s * (j > g)
                y = Y - S.t * (i > p.index(j))
                out.append((x, y, C, D, S.b, S.a))
            X += C
        Y += D
    H = []
    for y in corners_y[:-1]:
        line = sorted((x, x + w) for x, h0, w, h, u, v in out if h0 <= y < h0 + h)
        x = 0
        for l, r in line:
            if l > x:
                H.append((x, y, l - x, S.t))
            require(x <= l)
            x = r
        require(x == S.W)
    return out, H


def catalogue(stats):
    rng = Random(395011)
    for m in range(2, 8):
        for p in permutations(range(m)):
            pred = direct_permutation(p)
            a = 2 * m + 1
            b = 2 * a - 2
            cols = tuple(rng.randrange(3) for _ in p)
            rows = tuple(rng.randrange(3) for _ in p)
            try:
                layout = realize(a, b, p, cols, rows, 2, 2)
            except ValueError:
                require(not pred, p)
                stats["forbidden"] += 1
                continue
            require(pred, p)
            S, G, T = layout
            out, H = slots(S, p, cols, rows)
            validate(S, G, H)
            for w, h in ((a, b), (b, a)):
                require(
                    corners([g[:4] for g in G if g[4:] == (w, h)])
                    == corners([g[:4] for g in out if g[4:] == (w, h)])
                )
            cat = prod(
                comb(2 * len(v.strips), len(v.strips)) // (len(v.strips) + 1) for v in T
            )
            cap = (comb(2 * m - 2, m - 1) // m) ** 2
            require(
                cat <= cap
                and (cat == cap)
                == (tuple(p) in (tuple(range(m)), tuple(reversed(range(m)))))
            )
            stats["Baxter permutations"] += 1


def physical(S, filtering=False):
    """Enumerate complete tile sets on a skyline. The only optional pruning
    is the two allowed residue products for empty positions.
    """
    W, H, a, b = S.W, S.H, S.a, S.b
    N = max(W, H)
    slack = list(range(N + 1))
    for t in range(1, N + 1):
        for d in (a, b):
            if d <= t:
                slack[t] = min(slack[t], slack[t - d])

    def options(q, z):
        y = min(q)
        x = q.index(y)
        last = x
        while last < W and q[last] == y:
            last += 1
        r = last - x
        if slack[r] > z:
            return
        for w, h in ((a, b), (b, a)):
            if y + h <= H and w <= r and slack[r - w] <= z:
                yield q[:x] + (y + h,) * w + q[x + w :], z, (x, y, w, h)
        if filtering and not (
            x % b < S.s
            and y % b < S.t * S.K
            and x % a >= a - S.K * S.s
            and y % a >= a - S.t
        ):
            return
        if z and slack[r - 1] < z:
            yield q[:x] + (y + 1,) + q[x + 1 :], z - 1, None

    @lru_cache(None)
    def count(q, z):
        if min(q) == H:
            return int(not z)
        if sum(slack[H - k] for k in q) > z:
            return 0
        return sum(count(r, j) for r, j, t in options(q, z))

    def emit(q, z):
        if min(q) == H:
            yield ()
            return
        for r, j, t in options(q, z):
            if count(r, j):
                for tail in emit(r, j):
                    yield tail if t is None else (t,) + tail

    n = count((0,) * W, W * H - a * b * S.n)
    answer = {tuple(sorted(T)) for T in emit((0,) * W, W * H - a * b * S.n)}
    require(len(answer) == n)
    count.cache_clear()
    return answer


def actual(stats):
    for a, b, K, s, t, prune in (
        (3, 4, 1, 1, 1, False),
        (3, 5, 1, 1, 1, False),
        (4, 7, 2, 1, 1, False),
        (5, 7, 2, 1, 1, False),
        (5, 9, 3, 1, 1, False),
        (5, 8, 1, 2, 2, False),
        (7, 12, 2, 2, 2, False),
        (9, 16, 3, 2, 2, True),
        (6, 11, 4, 1, 1, True),
        (7, 13, 5, 1, 1, True),
    ):
        S = Plan(a, b, K, s=s, t=t)
        got = physical(S, prune)
        expected = {
            expand(realize(a, b, p, s=s, t=t).arrays)
            for p in permutations(range(K + 1))
            if direct_permutation(p)
        }
        require(got == expected, S)
        stats["residue-pruned optima" if prune else "unfiltered optima"] += len(got)
        stats["exact cover boards"] += 1


def invalid(stats):
    S = Plan.from_board(66, 70, 9, 16)
    for func, args in (
        (Plan, (2, 3, 1)),
        (Plan, (3, 6, 1)),
        (Plan, (9, 16, 4, 0, 0, 2, 2)),
        (Plan, (3, 4, True)),
        (Plan, (9, 16, 1, -1)),
        (Plan.from_board, (66, 71, 9, 16)),
        (realize, (6, 11, (1, 3, 0, 2))),
        (realize, (6, 11, (0, 0))),
        (realize, (6, 11, (0, 1), (0, -1))),
        (S.tile, (S.n,)),
        (S.grid, (-1,)),
        (S.locate, (S.W, 0)),
        (S.vacancy, (S.K,)),
    ):
        try:
            func(*args)
        except (ValueError, IndexError):
            stats["invalid rejected"] += 1
        else:
            raise ArithmeticError((func, args))


def main():
    stats = Counter()
    rng = Random(418)
    for a in range(3, 15):
        for b in range(a + 1, 22):
            if gcd(a, b) > 1:
                continue
            for K in range(1, a - 1):
                for J, L in product((0, 3), (0, 5)):
                    indexed(Plan(a, b, K, J, L), rng, stats)
    for _ in range(700):
        while True:
            a = rng.randrange(4, 17)
            b = rng.randrange(a + 1, 30)
            s, t = rng.randrange(1, a), rng.randrange(1, a)
            K = rng.randrange(1, a)
            if gcd(a, b) == 1 and K * s + t < a and s + K * t < b:
                break
        J, L = rng.choice(((0, 0), (1, 0), (0, 1), (0, 0), (0, 0)))
        S = Plan(a, b, K, J, L, s, t)
        R = profile(S)
        require(R >= S.n and (R == S.n) == S.sharp, S, R)
        indexed(S, rng, stats, S.n < 200)
        stats["tight prices" if S.sharp else "strict prices"] += 1
    print(dict(stats), flush=True)
    catalogue(stats)
    print(dict(stats), flush=True)
    actual(stats)
    invalid(stats)
    print(dict(stats), flush=True)
    for e in (16, 128, 512, 4096):
        k = 1 << e
        S = Plan(3 * k + 1, 4 * k + 1, k - 1, k, k)
        require(S == Plan.from_board(S.W, S.H, S.a, S.b))
        require(S.C == 3 * S.b and S.D == 4 * S.a and not S.sharp)
        for t in (0, S.first - 1, S.first, S.n // 2, S.n - 1):
            x, y, w, h = S.tile(t)
            j, index = S.locate(x + w - 1, y + h - 1)
            require(index == t and 0 <= j < S.count)
        stats["large queries"] += 5
        stats["largest grid count bits"] = S.count.bit_length()
        stats["largest tile count bits"] = S.n.bit_length()
    print(dict(stats))
    print("PASS")


if __name__ == "__main__":
    main()
