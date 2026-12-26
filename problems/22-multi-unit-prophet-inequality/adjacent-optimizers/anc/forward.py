"""An independent replay with forward path scores and marked path splitting."""

from math import comb
from pathlib import Path

B = 10**50
D = 10**40


def audit(k, n, c, rows, special=0):
    R = n - k
    nodes = [
        (a, b) for t in range(n + 1) for a in range(k + 1) if 0 <= (b := t - a) <= R
    ]
    keys = [(k - 1 - i // R, R - 1 - i % R) for i, _, _, _ in rows]
    prob = [p for _, p, _, _ in rows]
    knots = [t for _, _, t, _ in rows]
    height = [d for _, _, _, d in rows]
    assert sorted(keys) == sorted((a, b) for a, b in nodes if a < k and b < R)
    assert all(
        v + B // 10**6 < p < t - B // 10**6 for v, p, t in zip([0] + knots, prob, knots)
    )
    assert knots[-1] < B - B // 10**14
    weights = [x - y for x, y in zip(height, height[1:] + [0])]
    joins = [i for i, w in enumerate(weights) if w == 0]
    if joins:
        assert len(joins) == 1 and k == 2
        u = joins[0]
        assert u + 1 < len(keys)
        (a, b), (e, f) = sorted(keys[u : u + 2])
        assert a == 0 and e == 1 and b < f
    assert bool(joins) == (special != 0 or (k == 2 and n in {12, 14, 37}))
    assert min(weights) >= 0 and height[-1] > 0
    small = min([c] + [w for w in weights if w > 0])
    assert small * 10**6 >= B
    # Maximum and minimum *complete* path scores by forward relaxation.
    # Build the cost by summing contributions of cuts, independently for each edge.
    cost = {}
    rate = dict(zip(keys, prob))
    for i, key in enumerate(keys):
        cost[key] = tuple(
            c * B
            + sum(
                w * (t if h < i else B * bit)
                for h, (w, t) in enumerate(zip(weights, knots))
            )
            for bit in (0, 1)
        )
    terminal = c * B + sum(t * w for t, w in zip(knots, weights))
    total = B**n
    visit = dict.fromkeys(nodes, 0)
    visit[0, 0] = total
    lo = {(0, 0): 0}
    hi = {(0, 0): 0}
    S = {}
    Z = {}
    for a, b in nodes[:-1]:
        at = a, b
        pr = rate.get(at, B if a < k else 0)
        costs = cost.get(at, (0, terminal + (B * special if a == 0 else 0)))
        for bit, to, edge in [(1, (a + 1, b), S), (0, (a, b + 1), Z)]:
            if to not in visit:
                continue
            edge[at], r = divmod(visit[at] * (pr if bit else B - pr), B)
            assert r == 0 and edge[at] > 0
            visit[to] += edge[at]
            lo[to] = min(lo.get(to, lo[at] + costs[bit]), lo[at] + costs[bit])
            hi[to] = max(hi.get(to, 0), hi[at] + costs[bit])
    assert (
        visit[k, R] == total
        and sum(S.values()) == k * total
        and sum(Z.values()) == R * total
    )
    assert all(visit[v] * 10**5 > total and S[v] * 10**8 > total for v in keys)
    L = sum(S.values()) + sum(Z[v] for v in keys)
    target = L * D // (n * total)
    assert target * 2 > D and n * target * total <= L * D
    den = n * c * total
    # For each cut compare with the tangent on the entire unit interval.
    # Intercept is k times the tail strictly beyond k.
    for i, u in enumerate(knots):
        pmf = [comb(n, j) * u**j * (B - u) ** (n - j) for j in range(n + 1)]
        y = sum(min(k, j) * p for j, p in enumerate(pmf))
        x = k * sum(pmf[k + 1 :])
        slope, r = divmod((y - x) * B, u)
        assert r == 0
        den += weights[i] * y
        intercept = sum(S[v] for v in keys[: i + 1])
        visited = sum(visit[v] for v in keys[i + 1 :]) + sum(S[a, R] for a in range(k))
        for q in [0, 1]:
            test = (intercept + visited * q) * D - target * (x + slope * q)
            assert test >= 0
            if i in joins and not special:
                assert test * 10**4 > total * D
        # Compare adjacent knots directly with selection and visit masses.
        e = keys[i]
        assert (
            min(
                B * S[e] - (knots[i - 1] if i else 0) * visit[e],
                u * visit[e] - B * S[e],
            )
            * 10**9
            > 2 * B * total
        )
    if special:
        return (S, Z, total, target), den, hi[k, R]
    assert target * den * B <= hi[k, R] * D * total < (target + 1) * den * B
    assert (hi[k, R] * D * total - target * den * B) * 10**32 < small * D * total * B
    for a, b in keys:
        if a < k - 1 and b > 0:
            assert keys.index((a + 1, b - 1)) < keys.index((a, b))
    radius = 10**36
    for t in knots:
        assert 2500 * k * (k + 1) * comb(n, k + 1) * (t - radius) ** (k - 1) * (
            B - t - radius
        ) ** (R - 1) > B ** (n - 2)
    # Any suffix path difference extends to a complete path difference.
    spread = hi[k, R] - lo[k, R]
    assert spread * 10**47 < B**2
    gamma = (B - knots[-1] - radius) ** (n - 1)
    error = n * (spread + (6 * max(height) + 2 * n * c) * radius)
    assert gamma * small > 2 * error * B ** (n - 2) and gamma * 2000000 > B ** (n - 1)
    return S, Z, total, target


def couple(k, n, long, short, trial=False):
    R = n - k
    S, Z, U, v = long
    T, A, V, w = short
    assert U == V * B and w > v + 1
    T = {pt: x * B for pt, x in T.items()}
    A = {pt: x * B for pt, x in A.items()}

    def split(a, b):
        return sum(T[a, h] - S[a, h] for h in range(b))

    if k == 2 and n == 42 and not trial:
        # Keeping both slots up to the last rejection.
        assert S[0, R] * 10**6 > 40349 * U and T[0, R - 1] * 10**6 < 40313 * U
        assert (S[0, R] - T[0, R - 1]) * 10**8 > 3721 * U
        return "last two"
    if k == 7:
        assert 317890 * U < S[0, 0] * 10**6 < 317891 * U
        assert 317362 * U < T[0, 0] * 10**6 < 317363 * U
        assert (S[0, 0] - T[0, 0]) * 10**8 > 52826 * U
        return "first"
    if k == 5:
        for a, left, right in [(k - 1, 70, 73), (0, 144, 149)]:
            u = S[a, R - 2]
            y = 1000 * (u - split(a, R - 2))
            assert left * u + U // 10**6 < y < right * u - U // 10**6
    # Produce the whole two-copy acyclic flow, including the exhausted row.
    mass = {(0, 0, 0): U}

    def move(a, b, f, aa, bb, g, x):
        assert x >= 0
        mass[a, b, f] = mass.get((a, b, f), 0) - x
        mass[aa, bb, g] = mass.get((aa, bb, g), 0) + x

    for a in range(k + 1):
        post = 0
        prefix = 0
        mx = 0
        for b in range(R + 1):
            if a < k:
                s = split(a, b)
                if 0 < b < R and not trial:
                    assert min(s, S[a, b] - s) * 10**7 > U
                move(a, b, 0, a + 1, b, 0, S[a, b] - s)
                move(a, b, 1, a + 1, b, 1, s)
                nxt = split(a, b + 1) if b < R else 0
                assert S[a, b] - s + nxt == T.get((a, b), 0)
            if b < R:
                shortedge = A.get((a, b), 0)
                longedge = Z[a, b]
                if a < k and b:
                    # Every nonempty interval ending in the preceding column.
                    assert (prefix + longedge - mx) * 10000 > U
                mx = max(mx, prefix)
                prefix += longedge - shortedge
                after = max(0, post + shortedge - longedge)
                keep = shortedge - after
                move(a, b, 0, a, b + 1, 0, keep)
                move(a, b, 1, a, b + 1, 1, post)
                move(a, b, 0, a, b + 1, 1, longedge - post - keep)
                post = after
    assert mass.pop((k, R, 1)) == U and not any(mass.values())
    return "marked flow"


def main():
    data = iter(map(int, Path(__file__).with_name("input.txt").read_bytes().split()))
    last = None
    ratios = {}
    for k, n in [(2, j) for j in range(3, 43)] + [(5, 28), (5, 29), (7, 20), (7, 21)]:
        assert [next(data) for _ in range(3)] == [k, n, B]
        c = next(data)
        rows = [[next(data) for _ in range(4)] for _ in range(k * (n - k))]
        cur = audit(k, n, c, rows)
        result = (
            couple(k, n, cur, last)
            if (k, n) not in {(2, 3), (5, 28), (7, 20)}
            else "start"
        )
        if k == 2:
            ratios[n] = cur[-1]
        print(k, n, cur[-1], result)
        last = cur
    assert next(data, None) is None
    print("Checked all 44 horizons by forward propagation")
    dual_pair(ratios)


def dual_pair(ratios):
    # D times the lower limit on the maximum loss
    threshold = 4385535361009756167496 * 10**10
    lines = iter(Path(__file__).with_name("joint.txt").read_text().splitlines())
    tilted = {}
    for n in (41, 42):
        k, h, s, c, mark = map(int, next(lines).split())
        assert (k, h, s) == (2, n, B) and c > 0 and mark * (83 - 2 * n) > 0
        rows = [list(map(int, next(lines).split())) for _ in range(2 * (n - 2))]
        witness, z, best = audit(k, n, c, rows, mark)
        assert ratios[n] + 1 - witness[-1] < threshold + 10**10
        # D * B^(n+2) times the excess of the path bound over
        # the benchmark at the tested simultaneous guarantee.
        excess = D * best * B**n - B * z * (ratios[n] - threshold)
        tilted[n] = witness, excess, mark
    assert next(lines, None) is None
    short, x, a = tilted[41]
    long, y, b = tilted[42]
    assert x * B * (-b) + y * a < 0
    assert couple(2, 42, long, short, trial=True) == "marked flow"
    print("Joint loss floor in units of 10^-30", threshold // 10**10)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    main()
