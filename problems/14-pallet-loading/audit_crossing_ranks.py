"""Independent physical checks of crossing ranks. Standard library only."""

from collections import Counter
from itertools import product
from math import gcd
from random import Random

from waste_kernel import Instance, check_grids

from crossing_ranks import Plan, _split, analyze, parameters, solve


def need(condition, *info):
    if not condition:
        raise ArithmeticError(*info)


def original(a, b, k, l, d, e, s):
    beta, m = k * e, l * e
    c, q = k * d, l * d
    ell = -s * b % a
    D, F = ell * c % a, ell * m
    if not (D and D + F < b and F < a):
        return None
    W, H = (c + q) * b + s * D, (m + beta) * b + s * F
    n, rem = divmod(W * H - D * F, a * b)
    if rem:
        return None
    return Instance(W, H, a, b, n)


def objects(a_limit, b_limit):
    for a in range(3, a_limit + 1):
        for b in range(a + 1, b_limit + 1):
            if gcd(a, b) != 1:
                continue
            for s in (1, -1):
                ell = -s * b % a
                for m in range(1, (a - 1) // ell + 1):
                    for beta in range(1, a - m + 1):
                        e = gcd(m, beta)
                        k, l = beta // e, m // e
                        for d in range(1, a // (k + l) + 1):
                            X = original(a, b, k, l, d, e, s)
                            if X and parameters(*X):
                                yield X


def oracle(z, limit=5_000_000):
    W, H, a, b, n = z.W, z.H, z.a, z.b, z.n
    calls = 0

    def search(mask, count):
        nonlocal calls
        calls += 1
        if calls > limit:
            raise TimeoutError
        if not count:
            return ()
        if mask.bit_count() < count * a * b:
            return None
        p = (mask & (-mask)).bit_length() - 1
        y, x = divmod(p, W)
        for w, h in ((a, b), (b, a)):
            if x + w > W or y + h > H:
                continue
            cells = (((1 << w) - 1) * (((1 << (h * W)) - 1) // ((1 << W) - 1))) << p
            if mask & cells != cells:
                continue
            rest = search(mask ^ cells, count - 1)
            if rest is not None:
                return ((x, y, w, h),) + rest
        if (z.s * x - (z.s < 0)) % b < z.D and (z.s * y - (z.s < 0)) % b < z.F:
            return search(mask ^ (1 << p), count)
        return None

    return search((1 << (W * H)) - 1, n), calls


def test_layout(X, plan, stats, exhaust=True):
    grids = tuple(g for i in range(plan.slots) if (g := plan.grid_at(i)))
    need(check_grids(X, grids), X, plan, grids)
    stats["packings"] += 1
    stats["nonempty grids"] += len(grids)
    if not exhaust:
        return
    explicit = {
        (x + i * w, y + j * h, w, h)
        for x, y, w, h, c, r in grids
        for i in range(c)
        for j in range(r)
    }
    indexed = {tuple(plan.tile_at(i)[:4]) for i in range(X.n)}
    need(explicit == indexed and len(explicit) == X.n, X, plan, explicit ^ indexed)
    stats["indexed tiles"] += X.n
    if plan.scale == 1 and not plan.transposed and X.W * X.H < 10000:
        W, H, _, b, _ = X
        table = [[0] * b for _ in range(b)]
        painted = [False] * (W * H)
        for x, y, w, h in explicit:
            for j in range(y, y + h):
                for i in range(x, x + w):
                    p = j * W + i
                    need(not painted[p])
                    painted[p] = True
        for p, v in enumerate(painted):
            if not v:
                y, x = divmod(p, W)
                table[y % b][x % b] += 1
        z = plan.board
        for i, j in product(range(b), repeat=2):
            need(
                table[j][i]
                == int(
                    (z.s * i - (z.s < 0)) % b < z.D and (z.s * j - (z.s < 0)) % b < z.F
                )
            )
        stats["painted boards"] += 1


def small():
    stats = Counter()
    for X in objects(16, 30):
        z = parameters(*X)
        result = analyze(z)
        if result is None:
            stats["outside"] += 1
            continue
        stats[(z.s, "yes" if result else "no")] += 1
        stats["at least one wrap"] += int(z.g > 0)
        if result and (stats["packings"] < 300 or z.g and X.n <= 95):
            test_layout(X, result, stats)
            if z.g and stats["large scaling"] < 16:
                h = 2**800 + 123
                Y = Instance(X.H * h + h // 2, X.W * h + 3, X.b * h, X.a * h, X.n)
                result2 = solve(*Y)
                need(result2, Y)
                test_layout(Y, result2, stats)
                stats["large scaling"] += 1
        if X.n <= 25 and X.W * X.H < 3800:
            oracle_result, calls = oracle(z)
            need(bool(oracle_result) == bool(result), X, z)
            stats["exact yes" if result else "exact no"] += 1
            stats["oracle nodes"] += calls
    print("small", dict(stats), flush=True)


def two():
    stats = Counter()
    rng = Random(9031)
    for _ in range(20000):
        a = rng.randrange(8, 600)
        m = rng.randrange(1, min(45, a // 2), 2)
        ell = rng.randrange(1, (a - 1) // m + 1)
        if gcd(ell, a) > 1:
            continue
        s = rng.choice([1, -1])
        b = 2 * a - s * ell
        d = rng.randint(1, max(1, (a - 1) // (m + 2)))
        z0 = original(a, b, 2, m, d, 1, s)
        if not z0:
            continue
        z = parameters(*z0)
        if z is None:
            continue
        result = _split(z)
        T = [j for j in range(z.c + 1) if j * z.ell % z.a <= z.D]
        allowed = 1
        for _ in range(m):
            new = 0
            for j in T:
                new |= allowed << j
            allowed = new
        need(bool(result) == bool((allowed >> z.q) & 1), z, T, result)
        stats["yes" if result else "no"] += 1
        stats["hard form"] += int(z.g * z.mu >= z.ell)
        stats["odd wrap"] += z.g % 2
        if result:
            plan = Plan(z, runs=result)
            if stats["packings"] < 300 or (
                z.g * z.mu >= z.ell and stats["packings"] < 1200
            ):
                test_layout(z0, plan, stats, z.n < 1000)
    print("two", dict(stats), flush=True)


def wide():
    rng = Random(235)
    stats = Counter()
    for _ in range(50000):
        a = rng.randrange(7, 800)
        m = rng.randrange(1, min(28, a // 2))
        beta = rng.randrange(1, min(32, a - m + 1))
        e = gcd(m, beta)
        k, l = beta // e, m // e
        maxd = a // (k + l)
        if not maxd:
            continue
        d = rng.randint(1, maxd)
        s = rng.choice([1, -1])
        ell = rng.randint(1, (a - 1) // m)
        if gcd(a, ell) != 1:
            continue
        b = 2 * a - s * ell
        X = original(a, b, k, l, d, e, s)
        if not X:
            continue
        z = parameters(*X)
        if z is None or z.g == 0 or z.g * z.mu >= z.ell:
            continue
        result = analyze(z)
        if result is None:
            continue
        stats["yes" if result else "no"] += 1
        stats["max g"] = max(z.g, stats["max g"])
        if not result:
            continue
        x = [[0] * m for _ in range(beta)]
        for j in range(m):
            for h in range(z.g):
                x[(j + h * m) % beta][j] += z.unit
        col = m - 1
        slack = z.c - z.unit * z.g
        for i in range(beta):
            rem = z.q - sum(x[i])
            while rem:
                need(col >= 0)
                n = min(rem, slack)
                x[i][col] += n
                rem -= n
                slack -= n
                if not slack:
                    col -= 1
                    slack = z.c - z.unit * z.g
        for row in x:
            need(sum(row) == z.q)
        for column in zip(*x):
            need(sum(column) == z.c)
            need(sum(v * z.ell % z.a for v in column) == z.D)
        for _ in range(3):
            i, j = rng.randrange(1, beta + 1), rng.randrange(1, m + 1)
            row, sg = result._row(i, j)
            column, cg = result._col(i, j)
            need(row == sum(x[i - 1][:j]))
            need(column == sum(v[j - 1] for v in x[:i]))
            need(sg == sum(v * z.ell % z.a for v in x[i - 1][:j]))
            need(cg == sum(v[j - 1] * z.ell % z.a for v in x[:i]))
        if stats["packings"] < 250:
            test_layout(X, result, stats, False)
    print("large ranks", dict(stats), flush=True)


if __name__ == "__main__":
    small()
    two()
    wide()
