"""Exact grid tests from Section 8. Run from the article's repository directory.

Use the original unscaled records from input.txt. No extremality property
of a trial, statistical estimate or theorem on the size of the drop is used.
"""

from itertools import groupby
from math import comb, gcd, isqrt
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT.parent / "adjacent-optimizers" / "anc" / "input.txt"
S = 10**50
REPORT = 10**12


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def records():
    data = iter(tuple(map(int, s.split())) for s in SOURCE.read_text("ascii").splitlines())
    result = {}
    for k, n, unit, c in data:
        require(unit == S and 0 < k < n and c > 0 and (k, n) not in result, "header")
        m = k * (n - k)
        rows = [next(data) for _ in range(m)]
        require(sorted(i for i, *_ in rows) == list(range(m)), "cells")
        require(all(0 < p < S and 0 < x < S and d > 0 for i, p, x, d in rows),
                "probability or value")
        result[k, n] = c, rows
    expected = {(2, n) for n in range(3, 43)} | {(5, 28), (5, 29), (7, 20), (7, 21)}
    require(result.keys() == expected, "input pairs")
    return result


def law(L, H, trial):
    # The old intervals have lengths in units of 1/S. Stretch by L,
    # cut into consecutive groups of width S and average each group.
    c, rows = trial
    total = c * S
    end = 0
    pieces = []
    for _, _, right, d in rows + [(0, 0, S, 0)]:
        require(end < right and (not pieces or d <= pieces[-1][1]), "body order")
        total += (right - end) * d
        pieces.append((right * L, d))
        end = right
    cursor = left = 0
    credit = c * S * L
    vals = []
    exact_sum = 0
    for ticket in range(1, L + 1):
        right, s = S * ticket, credit
        credit = 0
        while left < right:
            limit, d = pieces[cursor]
            z = min(limit, right)
            s += (z - left) * d
            left = z
            if z == limit:
                cursor += 1
        exact_sum += s
        vals.append((s * H + total - 1) // total)
    require(exact_sum == L * total and cursor == len(pieces), "exact normalization")
    require(L * H <= sum(vals) < L * (H + 1), "rounded mean")
    require(vals == sorted(vals, reverse=True) and 0 <= vals[-1] <= vals[0] <= L * H,
            "integer rewards")
    atoms = [(x, sum(1 for _ in g)) for x, g in groupby(vals)]
    require(len(atoms) <= 2 * len(rows) + 2, "distinct values")
    return atoms


def benchmark(L, n, k):
    # Expected truncated count in units of L^(-n), via missing slots.
    target = k * L**n
    terms = [(k - i) * comb(n, i) for i in range(k)]

    def value(a):
        q = L - a
        short = sum(w * a**i * q**(k - i - 1) for i, w in enumerate(terms))
        return target - q**(n + 1 - k) * short

    return value


def rewards(L, n, k, atoms):
    # Both are multiplied by L^n. Maximize after observing each atom.
    v = [0] * (k + 1)
    scale = 1
    for _ in range(n):
        v = [0] + [
            sum(w * max(v[j], scale * x + v[j - 1]) for x, w in atoms)
            for j in range(1, k + 1)
        ]
        scale *= L
    K = benchmark(L, n, k)
    p = i = 0
    for x, w in atoms:
        p += x * (K(i + w) - K(i))
        i += w
    require(i == L and 0 < v[k] <= p, "rewards")
    return v[k], p


def policy(k, t, R, p):
    m = t - k
    require(m > 0 and len(p) == k * m, "policy dimensions")
    x = {(k, m): R**t}
    visits = []
    slope = 0
    for j in range(k, 0, -1):
        for b in range(m, 0, -1):
            a = p[(j - 1) * m + b - 1]
            u, rem = divmod(x[j, b], R)
            require(rem == 0 and 0 <= a <= R, "nonintegral transition")
            visits.append((a, u))
            for dest, rate in (((j - 1, b), a), ((j, b - 1), R - a)):
                x[dest] = x.get(dest, 0) + u * rate
            slope += x[j, b]
        slope += j * x[j, 0]
    return sorted(visits), slope


def grid(k, t, L, R, rates):
    # C(i/L) has denominator L R^t. Update only the changed min terms.
    if k == t:
        return 1, 1, 1
    visits, slope = policy(k, t, R, rates)
    K = benchmark(L, t, k)
    unit, scale = L * R**t, L**t
    best_a, best_b, where = 2, 1, 0
    index = intercept = 0
    for i in range(1, L + 1):
        while index < len(visits) and visits[index][0] * L <= R * i:
            a, v = visits[index]
            intercept += v * a * L
            slope -= v * R
            index += 1
        x = (intercept + slope * i) * scale
        y = K(i) * unit
        require(0 < x <= y, "coverage above the prophet")
        if x * best_b < y * best_a:
            best_a, best_b, where = x, y, i
    require(x == y and index == len(visits), "end of mesh")
    g = gcd(best_a, best_b)
    return best_a // g, best_b // g, where


def one_choice():
    # Remark 8.5. A two-draw law beats the uncorrected grid guarantee.
    L, H = 512 * 3**3, 4096 * 3**2
    R = 3 * H
    a, b, i = grid(1, 2, L, R, {0: 32395})
    require((a, b, i) == (540533893, 633263600, 8098), "grid minimum")
    v, p = rewards(10**6, 2, 1, [(414001, 1), (1, 585999), (0, 414000)])
    require(v * 828301793 == p * 707000000, "short-law ratio")
    require(10**5 * v < 85356 * p and 85356 * b < 10**5 * a, "uncorrected grid")
    atoms = [(H * (12 + 3 * L) // 8, 1), (H * 3 // 2, 3455), (H, 3456), (0, 6912)]
    require(sum(x * w for x, w in atoms) == L * H, "long-law mean")
    v, p = rewards(L, 3, 1, atoms)
    require(v * 233296589 == p * 191102976, "long-law ratio")
    require(2 * L * b * v < (2 * L - 3) * a * p, "corrected grid")
    lower = REPORT * (2 * L - 3) * a // (2 * L * b)
    upper = -(-(REPORT * v) // p)
    require(upper < lower, "one-choice rounded bounds")
    print(1, 3, L, len(atoms), i, lower, upper)


def compare(k, n, trials):
    require(2 <= k < n, "multi-unit trial range")
    L, H = (32 * n**2 + k - 1) // k, 4096 * n**2
    R = n * H
    atoms = law(L, H, trials[k, n])
    v, p = rewards(L, n, k, atoms)
    rates = {i: ((R - 1) * a + S - 1) // S for i, a, _, _ in trials[k, n - 1][1]}
    a, b, i = grid(k, n - 1, L, R, rates)
    # g=a/b, e=15 n^2/(16 k D L^2), D^2=k(n-k)/n.
    d = k * (n - k)
    u = 16 * k * L**2
    w = 15 * n**2
    x = u * (a * p - b * v)
    require(x > 0 and d * x**2 > n * (w * a * p)**2, "grid separation")
    # Ceiling of REPORT*e, avoiding a floating-point square root.
    z = n * (REPORT * w)**2
    den = d * u**2
    up = 1 + isqrt((z - 1) // den)
    require((up - 1)**2 * den < z <= up**2 * den, "outward rounding")
    lower = (REPORT - up) * a // b
    upper = -(-(REPORT * v) // p)
    require(upper < lower, "rounded intervals overlap")
    print(k, n, L, len(atoms), i, lower, upper)


if __name__ == "__main__":
    one_choice()
    inputs = records()
    for k, n in sorted(inputs):
        if (k, n - 1) in inputs:
            compare(k, n, inputs)
