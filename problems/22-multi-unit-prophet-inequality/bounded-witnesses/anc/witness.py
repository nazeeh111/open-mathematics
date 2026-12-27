"""Forward policy bounds, ordinary laws and critical reward caps.

Run with python3 -I -B anc/witness.py. No ratio table is read.
Data come from input.txt and caps.txt. The certificates use only integers.
The time and rejection budgets are denoted by n and m.
"""

from math import comb
from pathlib import Path


S = 10**50
Q = 10**40
T = 10**20


def check(ok, key):
    if not ok:
        raise ArithmeticError(key)


def bernstein(k, n, x):
    """Return K(x/S) and its derivative, both multiplied by S^n."""
    w = [comb(n, j) * x**j * (S - x)**(n - j) for j in range(n + 1)]
    value = sum(min(k, j) * mass for j, mass in enumerate(w))
    derivative = n * S * sum(
        comb(n - 1, j) * x**j * (S - x)**(n - 1 - j) for j in range(k)
    )
    return value, derivative


def policy(k, n, rows, tilt=None):
    """Propagate occupancy, then minorize every affine piece at both ends."""
    m = n - k
    w = {(k, m): S**n}
    p = {divmod(i, m): r for i, r, _, _ in rows}
    order = [(i // m + 1, i % m + 1) for i, *_ in rows]
    check(set(p) == {(j, b) for j in range(k) for b in range(m)}, "state set")
    forced = 0
    for j in range(k, 0, -1):
        for b in range(m, 0, -1):
            mass, rem = divmod(w[j, b], S)
            check(mass > 0 and not rem, "nonintegral visit")
            accept = p[j - 1, b - 1]
            for dest, rate in (((j - 1, b), accept), ((j, b - 1), S - accept)):
                w[dest] = w.get(dest, 0) + mass * rate
        forced += j * w[j, 0]
    slope = forced + sum(w[state] for state in order)
    scale = S**n
    lower = Q * slope // (n * scale)
    intercept = last = 0
    if tilt is None:
        cap, fee, first = 0, 0, 0
    else:
        cap, fee, first, lower = tilt
        # The uncorrected policy cannot give the required ratio.
        check(Q * slope < n * scale * lower, "unrestricted initial slope")

    def endpoints(t):
        value, der = bernstein(k, n, t)
        for q in (0, 1):
            left = S * T * (intercept + q * slope)
            left += fee * scale * (T - q * cap)
            right = T * lower * (S * value + (q * S - t) * der)
            slack = Q * left - right
            check(slack >= 0 and (not fee or slack > 0), (k, n, t, q))
        # The last slack is at q = 1. Would the larger cap fail there?
        return slack < Q * fee * scale

    fails = endpoints(first)
    for state, (_, rate, knot, _) in zip(order, rows):
        check(last < rate < S and 0 < knot < S, "cutoffs")
        check(tilt is not None or rate < knot, "bracket order")
        last = rate
        slope -= w[state]
        intercept += w[state] // S * rate
        fails = endpoints(knot) or fails
    check(tilt is None or fails, "next cap passed with the same data")
    check(slope == forced and slope + intercept == k * scale, "selection total")
    return lower


def construct(k, n, c, rows, cap=None, den=1, single=False):
    """Use the sorted quantile partition with one new breakpoint."""
    if cap is None:
        cap = {5: 9, 7: 4}.get(k, 179 if n == 42 else 4 + (n * n + 9) // 10)
    knots = [0, *(x[2] for x in rows), S]
    values = [x[3] for x in rows] + [0]
    check(all(x < y for x, y in zip(knots, knots[1:])), "knot order")
    check(values == sorted(values, reverse=True), "body order")
    base = S * c + sum((y - x) * d for x, y, d in zip(knots, knots[1:], values))
    space = cap * base - den * S * values[0]
    check(single or space > 0, "height")
    r = 1 if single else -(-(den * S**2 * c) // space)
    check(0 < r < S, "ticket")
    grid = sorted(set(knots + [r]))
    total = 0
    items = []
    for x, y in zip(grid, grid[1:]):
        d = values[sum(t <= x for t in knots) - 1]
        reward = r * d + (S * c if y <= r else 0)
        total += (y - x) * reward
        items.append((y, reward, total))
    check(total == base * r and len(items) <= k * (n - k) + 2, "size or mean")
    if not single:
        check(max(d for _, d, _ in items) * S * den < cap * total, "cap")
    return cap, r, items


def evaluate(k, n, items):
    # A deterministic threshold can take a prefix. Include the empty prefix.
    old = [0] * (k + 1)
    for i in range(n):
        step = [(y, S**i * z) for y, _, z in items] + [(0, 0)]
        old = [0] + [
            max(z + y * old[j - 1] + (S - y) * old[j] for y, z in step)
            for j in range(1, k + 1)
        ]
    prophet = 0
    for (t, d, _), (_, f, _) in zip(items, items[1:] + [(S, 0, 0)]):
        check(d >= f, "order")
        if d > f:
            prophet += (d - f) * bernstein(k, n, t)[0]
    check(0 < old[k] <= prophet, "reward")
    return old[k], prophet


def critical(path, scores, required):
    data = iter(tuple(map(int, row.split())) for row in path.read_text("ascii").splitlines())
    result = {}
    for k, n, cap, fee, first, c in data:
        check((k, n) in required and (k, n) not in result, "critical scope")
        check(cap > T and fee > 0 and 0 < first < S and c > 0, "header")
        rows = [next(data) for _ in range(k * (n - k))]
        low = scores[k, n - 1]
        check(all(d > 0 for _, _, _, d in rows), "positive rewards")
        # The lower test uses the strict UPPER bracket at the shorter horizon.
        policy(k, n, rows, (cap, fee, first, low + 1))
        _, h, items = construct(k, n, c, rows, cap + 1, T)
        check(T * S * items[0][1] > cap * items[-1][2], "law at smaller cap")
        v, p = evaluate(k, n, items)
        check(Q * v < low * p, "critical ratio")
        result[k, n] = (cap, h, Q * v // p)
    check(set(result) == required, "critical pairs")
    check(all(result[2, n][0] + 1 < result[2, n + 1][0] for n in range(4, 42)),
          "overlapping critical intervals")
    check(result[2, 4][0] > T, "first interval")
    for key, j in [((2, 42), 17720721503552507981750), ((5, 29), 794868810369912068248),
                   ((7, 21), 333418241534215376073)]:
        check(result[key][0] == j, "printed critical cap")
    for (k, n), row in sorted(result.items()):
        print("Critical", k, n, *row)


def main():
    root = Path(__file__).resolve().parent
    file = root / "input.txt"
    if not file.exists():
        file = root.parent.parent / "adjacent-optimizers/anc/input.txt"
    data = iter(tuple(map(int, row.split())) for row in file.read_text("ascii").splitlines())
    scores, trials = {}, {}
    for k, n, scale, c in data:
        check(scale == S and c > 0 and (k, n) not in scores, "header")
        rows = [next(data) for _ in range(k * (n - k))]
        scores[k, n] = policy(k, n, rows)
        _, _, single = construct(k, n, c, rows, single=True)
        v, p = evaluate(k, n, single)
        check(scores[k, n] * p < Q * v < (scores[k, n] + 1) * p,
              "shorter upper bracket")
        if (k, n) == (2, 42):
            _, _, adverse = construct(k, n, c, rows, 178)
            x, y = evaluate(k, n, adverse)
            check(x * 10**9 > 843760578 * y, "original trial under 178")
        if (k == 2 and n > 3) or (k, n) in {(5, 29), (7, 21)}:
            cap, r, items = construct(k, n, c, rows)
            trials[k, n] = (cap, r, *evaluate(k, n, items))
    expected = {(2, n) for n in range(3, 43)} | {(5, 28), (5, 29), (7, 20), (7, 21)}
    check(set(scores) == expected and len(trials) == 41, "scope")
    check((scores[2, 41] + 1) * 10**9 < 843760076 * Q, "41-draw upper bound")
    for (k, n), (cap, r, online, prophet) in sorted(trials.items()):
        check(Q * online < scores[k, n - 1] * prophet, (k, n))
        print("Witness", k, n, cap, r, Q * online // prophet)
    critical(root / "caps.txt", scores, set(trials))


if __name__ == "__main__":
    main()
