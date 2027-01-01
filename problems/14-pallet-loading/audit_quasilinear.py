"""Branch thresholds, kernel reordering, binary guards, and small all-count decisions."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd
from pathlib import Path
from random import Random

import waste_kernel as wk

import quasilinear as unified


def require(ok, *details):
    if not ok:
        raise ArithmeticError(details)


def footprint(problem, grids):
    W, H, a, b, n = problem
    rectangles = []
    occupied = 0
    for x, y, w, h, m, k in grids:
        require(type(x) == type(y) == type(w) == type(h) == type(m) == type(k) == int)
        require((w, h) in ((a, b), (b, a)) and 0 < m and 0 < k)
        r = x + m * w
        t = y + k * h
        require(0 <= x < r <= W and 0 <= y < t <= H)
        rectangles.append((x, r, y, t))
        occupied += m * k
    active = []
    for x, r, y, t in sorted(rectangles):
        active = [s for s in active if s[0] > x]
        require(all(v <= y or t <= u for _, u, v in active), "overlap")
        active.append((r, y, t))
    require(occupied == n)


def cells(W, H):
    return set(product(range(W), range(H)))


def covered(grid):
    x, y, w, h, c, r = grid
    return set(product(range(x, x + w * c), range(y, y + h * r)))


def holes(board, grids):
    bins = cells(*board[:2])
    for g in grids:
        C = covered(g)
        require(C <= bins, g)
        bins -= C
    return bins


def partition(z):
    W, H, a, b, n = z
    p = a * b
    alpha = (H * pow(a, -1, b)) % b
    beta = (H * pow(b, -1, a)) % a
    T = a * alpha + b * beta
    R, e = divmod(H - T, p)
    require(e == 0 and R >= -1)
    return R


rng = Random(495931114)
stats = Counter()


def independently(task):
    if task.plan.answer is not None:
        require(task.answer == task.plan.answer and task.maximum_bytes == 0)
        stats["pre-decided"] += 1
        return
    z = task.plan.core
    W, H, a, b, n = max(z.W, z.H), min(z.W, z.H), z.a, z.b, z.n
    P = a * b
    K = W * H - n * P
    require(task.board == (W, H, a, b, n) and 2 <= a < b <= 6 * K)
    i = (
        next(j for j in range(b) if (H - a * j) % b == 0)
        if b < 100
        else (H * pow(a, -1, b)) % b
    )
    J = (H - a * i) // b
    number = max(0, 1 + J // a)
    R = number - 1
    require(partition(task.board) == R)
    deficit = max(min((W % d) * (H % d), (-W % d) * (-H % d)) for d in (a, b))
    if K < deficit:
        require(task.answer is False)
    elif number <= 2:
        require(task.method == "columns" and task.answer is None, "column branch", task)
        require(H < 3 * P and W < wk.width_threshold(H, a, b, K))
        require(task.maximum_bytes * 8 <= 40 * (K + 1) * W.bit_length() + 7)
        stats["columns " + str(number)] += 1
    elif W * H >= 400 * a * P * P:
        require(task.method == "long strips" and task.answer is True)
        g = (a - 1) * (b - 1)
        T = H - P * (number - 1)
        require(H >= T + 2 * P)
        require(H >= P + 2 * g or W >= 30 * a * P)
        stats["Section 2 needed"] += int(H < P + 2 * g)
        stats["long strips"] += 1
    else:
        require(task.method == "windows" and task.answer is None)
        require(H >= 2 * P)
        q = H // P
        require(q * q < 400 * a and W * H < 2400 * K * P * P)
        fields = 4096 * (2400 + 1) * K + (q + 1) * (a + 4) * K * (a <= 4)
        N = 10 + W * H + W + H + a + b
        size = (128 * N).bit_length()
        total = 0
        for d in (a, b):
            cap = 10000 * min(N, 2 + K + q * K // d) * size
            total += cap + cap.bit_length()
        require(task.maximum_bytes * 8 <= fields * W.bit_length() + total + 7)
        stats["windows"] += 1
    if task.answer is None:
        require(8 * task.minimum_bytes >= 2 * K * W.bit_length())
    require(task.maximum_bytes * 8 <= 2**27 * K * (K + 1).bit_length())
    stats["checked kernels"] += 1


def boundary():
    for a in range(2, 18):
        for b in sorted(set((a + 1, 2 * a + 1, 3 * a + 1, 5 * a + 1))):
            p = a * b
            for H in (
                2 * p,
                2 * p + a,
                2 * p + a + b,
                3 * p - 1,
                3 * p,
                4 * p + 3,
                11 * p + 1,
                26 * p + 1,
            ):
                t = (400 * a * p * p + H - 1) // H
                if t - 1 < H:
                    continue
                for W in (t - 1, t, t + 1):
                    X = W, H, a, b, W * H // p - 1
                    r = unified.classify(*X)
                    independently(r)
                    require(r.board == X)
                    if r.method == "long strips":
                        require(
                            unified.decode(*X, b"") == ()
                            and not unified.verify(*X, b"\0")
                        )
                        require(unified.decide(*X))
                    else:
                        require(not unified.verify(*X, b""))
                    if H == 2 * p:
                        require(r.method == ("windows" if W < t else "long strips"))
                        stats["boundary exact 2P"] += 1
    print("thresholds", dict(stats), flush=True)


def random():
    for _ in range(12000):
        a = rng.randrange(2, 70)
        b = rng.randrange(a + 1, 180)
        if gcd(a, b) != 1:
            continue
        p = a * b
        mode = rng.randrange(5)
        H = rng.randrange(b, 3 * p) if mode == 0 else rng.randrange(b, 400 * p)
        W = rng.randrange(H, 20000 * p + H)
        if mode == 2:
            W += (1 << rng.randrange(90, 600)) * p
        if mode == 3:
            H = (wk.LARGE_WALL + rng.randrange(100)) * p
            W = H + rng.randrange(p)
        if mode == 4:
            H = b + rng.randrange(8)
            W = H + rng.randrange(12)
        n = max(1, W * H // p - rng.randrange(0, 3))
        X = (W, H, a, b, n)
        if rng.randrange(2):
            X = (H, W, b, a, n)
        task = unified.classify(*X)
        independently(task)
        if task.plan.periods:
            stats["period removal"] += 1
        if task.plan.sides and (task.board.a, task.board.b) != (a, b):
            stats["side compression"] += 1
    print("random", dict(stats), flush=True)


def huge():
    for bits in (256, 4096, 16384):
        z = 1 << bits
        for X in (
            (z + 7, 7, 2, 3, 1),
            (z + 33, 8, 2, 3, 1),
            (z + 1, z + 3, 3, 4, 1),
            (z + 7, 11, 4, 7, 1),
            (z + 3, z + 8, z, z + 1, 1),
        ):
            t = unified.classify(*X)
            independently(t)
            require(unified.verify(*X, b"") == (t.answer is True))
            if t.answer is None:
                require(not unified.verify(*X, b"\0" * 10))
            stats["large guards"] += 1
    for data in (
        (0, 5, 2, 3, 1),
        (5, 5, 2, 3, True),
        (1.0, 5, 2, 3, 1),
        (1, 1, 1, 1, -1),
    ):
        require(not unified.verify(*data, b""))
    print("guards", dict(stats), flush=True)


def exact(W, H, a, b):
    choices = []
    for i in range(W * H):
        x = i % W
        y = i // W
        choices.append(
            [
                sum(((1 << w) - 1) << (j * W + i) for j in range(h))
                for w, h in ((a, b), (b, a))
                if x + w <= W and y + h <= H
            ]
        )

    @lru_cache(None)
    def solve(free):
        if not free:
            return 0
        m = free & -free
        i = m.bit_length() - 1
        ans = solve(free ^ m)
        for c in choices[i]:
            if free & c == c:
                ans = max(ans, 1 + solve(free ^ c))
        return ans

    answer = solve((1 << (W * H)) - 1)
    solve.cache_clear()
    return answer


def small():
    for W in range(1, 10):
        for H in range(1, W + 1):
            for a, b in [
                (1, 1),
                (1, 3),
                (2, 3),
                (3, 4),
                (3, 5),
                (4, 6),
                (4, 7),
                (5, 6),
                (7, 8),
            ]:
                expected = exact(W, H, a, b)
                for n in range(1, W * H // (a * b) + 2):
                    X = (W, H, a, b, n)
                    t = unified.classify(*X)
                    independently(t)
                    require(
                        unified.decide(*X) == (n <= expected),
                        "decision mismatch",
                        X,
                        t,
                        expected,
                    )
                    if t.answer is not None:
                        require(
                            t.answer == (n <= expected),
                            "arithmetic mismatch",
                            X,
                            t,
                            expected,
                        )
                        require(unified.verify(*X, b"") == t.answer)
                    else:
                        require(not unified.verify(*X, b""))
                        if n <= expected:
                            # Test one physical witness by direct search on the equivalent tiny kernel.
                            z = t.plan.core
                            G = wk.solve_core(z)
                            require(G is not None)
                            raw = unified.encode(*X, G)
                            out = unified.decode(*X, raw)
                            require(out)
                            footprint(X, out)
                            stats["tiny witnesses"] += 1
                    stats["small decisions"] += 1
    print("small", dict(stats), flush=True)


def replay():
    from replay_assembly import grids, rise, windmills
    from replay_elongated import example, kernel, long_side

    saved = [
        ("elongated-327", example(100), kernel(), 327),
        ("elongated-327", example(1 << 4096), kernel(), 327),
        ("elongated-452", *long_side(5), 452),
    ]
    for a, r, n in [(2, 1, 2959), (5, 2, 6006)]:
        X, T = windmills(a, r, padding=(2, 2))
        saved.append((f"window-{a}-{r}", X, grids(T), n))
    for tag, X, G, cost in saved:
        s = Counter()
        raw = unified.encode(*X, G, stats=s)
        require(
            bytes.fromhex(Path(__file__).with_name(tag + ".hex").read_text("ascii"))
            == raw
        )
        require(s["data bits"] == cost)
        task = unified.classify(*X)
        independently(task)
        result = unified.decode(*X, raw)
        require(result)
        footprint(X, result)
        if X[0] != X[1]:
            R = rise(X)
            lifted = unified.decode(*R, raw)
            require(lifted)
            footprint(R, lifted)
        print(
            tag,
            tuple(v.bit_length() for v in X),
            cost,
            "bits",
            len(result),
            "original grids",
        )
        for broken in (
            raw[:-1],
            raw + b"\x00",
            raw[: len(raw) // 2],
            bytearray(raw),
            raw[:-1] + bytes([raw[-1] | 1]),
        ):
            require(not unified.verify(*X, broken))
        stats["checked words"] += 1

    X = (27693, 65, 5, 6, 60001)
    task = unified.classify(*X)
    require(task.method == "long strips" and unified.decode(*X, b"") == ())
    require(not unified.verify(*X, b"\x00"))
    require(not unified.verify(*X[:4], X[4] + 1, b""))
    from audit_strip_construction import build

    K, G = build(*X[:4])
    require(K == 15)
    footprint(X, G)
    require(unified.decide(17, 11, 2, 3, 31))
    require(not unified.decide(649, 13, 3, 4, 703))
    print("Long-strip acceptance and direct check", X, len(G), "grids", flush=True)


def orientation(T):
    return tuple((y, x, h, w, d, c) for x, y, w, h, c, d in T)


def frames(a, copies, ph=2, pw=2, turn=False):
    b = a + 1
    side = a + b
    p = a * b
    x = copies * side
    W = x + p * pw
    H = side + p * ph
    raw = []
    for t in range(copies):
        o = t * side
        # Four tiles in each windmill, alternating chirality.
        R = [(0, 0, b, a), (b, 0, a, b), (a, b, b, a), (0, a, a, b)]
        if t % 2:
            R = [(v, u, h, w) for u, v, w, h in R]
        raw.extend((o + u, v, w, h, 1, 1) for u, v, w, h in R)
        if ph:
            raw.extend(((o, side, b, a, 1, ph * b), (o + b, side, a, b, 1, ph * a)))
    if pw:
        raw.extend(((x, 0, b, a, pw * a, 1), (x, a, a, b, pw * b, 1 + ph * a)))
    board = (W, H, a, b, (W * H - copies) // p)
    footprint(board, raw)
    if turn:
        return (H, W, b, a, board[4]), orientation(raw)
    return board, tuple(raw)


def sample(X, G):
    t = unified.classify(*X)
    require(t.method == "windows", X, t)
    footprint(X, G)
    c = Counter()
    data = unified.encode(*X, G, stats=c)
    require(0 < 8 * len(data) <= 8 * t.maximum_bytes)
    result = unified.decode(*X, data)
    require(result)
    footprint(X, result)
    require(holes(X, G) == holes(X, result))
    stats.update(c)
    stats["instances"] += 1
    print(X, len(data), "bytes", dict(c), flush=True)
    return data


def openband(a):
    b = a + 1
    P = a * b
    m = 2 * b + 1
    H = 2 * P + a * a
    x = b * m
    W = x + a + ((max(0, H - x - a) + b) // b) * b
    R = []
    R.append((0, 0, b, a, x // b, H // a))
    R.append((x, 0, a, b, 1, H // b))
    R.append((x + a, 0, b, a, (W - x - a) // b, H // a))
    return (W, H, a, b, sum(c * r for _, _, _, _, c, r in R)), R


def junctions():
    # The vacancy run begins at m*b, hence on a coarse line when floor(a/4)=1.
    for a in (5, 8):
        X, G = openband(a)
        sample(X, G)
    # Vertical and horizontal transposes exercise the clipping at the two
    # sides of the central junction. The added top consists of one period.
    X = (95, 85, 5, 6, 269)
    G = [
        (0, 0, 6, 5, 13, 11),
        (78, 0, 5, 6, 1, 9),
        (83, 0, 6, 5, 2, 11),
        (0, 55, 5, 6, 19, 5),
    ]
    sample(X, G)
    # Large faces with several internal T junctions and live comparison bits.
    for a, k in [(8, 6), (9, 6)]:
        X, G = frames(a, k, 2, 2)
        W, H, _, _, _ = X
        # Turn upside down, relabeling no residues.
        transformed = tuple((x, H - y - h * r, w, h, c, r) for x, y, w, h, c, r in G)
        sample(X, transformed)
    require(
        stats["additional columns"]
        and stats["exceptional cells"]
        and stats["fine vacancy cells"]
    )
    require(stats["variables"] and stats["logical cells"] and stats["long ranks"])
    print("junctions", dict(stats), flush=True)


if __name__ == "__main__":
    boundary()
    random()
    huge()
    small()
    replay()
    junctions()
    print("PASS", dict(stats))
