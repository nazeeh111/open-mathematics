"""Exact coefficient, price and range checks for the long-horizon theorem.

All amounts in the input are integers with denominators documented in the
paper. Running this file checks every interval, all 30 files, both affine
endpoints and the elementary arithmetic in the other parameter ranges.
"""

from fractions import Fraction as F
from pathlib import Path
from math import isqrt, prod
from runpy import run_path

S, T, U, P = 10**6, 10**8, 10**11, 10**9
M, Mu = 125000, 10**14
QMAX = 15 * P
BITS = 256


def need(ok, why):
    if not ok:
        raise ArithmeticError(why)


def ceiling(a, b=1):
    return -((-a) // b)


def ceilroot(a):
    return isqrt(a - 1) + 1


def sqfloor(a, b):
    return isqrt(a // b)


def terms(z):
    return [int(a) for a in z.split()]


def read(path):
    lines = iter(path.read_text().splitlines())
    l, u, j, R, J, n, mu, nprice = terms(next(lines))
    prices = [terms(next(lines)) for _ in range(nprice)]
    knots = [terms(next(lines)) for _ in range(n + 1)]
    data = [terms(next(lines)) for _ in range(2 * n + 1)]
    need(not list(lines), "unused rows")
    return l, u, j, R, J, n, mu, prices, knots, data


def validprice(p, c, x, j, mu):
    # price line c at p for lambda*q-c and the tangent at x
    need(0 <= c and 0 <= p and 0 <= x, "negative support")
    return c * Mu * U**j + P * mu * (j - 1) * x**j <= mu * j * p * x ** (j - 1) * U


def prices_ok(j, mu, v):
    need(j >= 2 and mu >= 1 and v and v[0][1] == 0, "tariff header")
    y = 0
    for i, (p, c, x) in enumerate(v):
        need(p >= y, "out of order")
        need(validprice(p, c, x, j, mu), ("tariff", i, "right"))
        if i:
            need(validprice(p, c, v[i - 1][2], j, mu), ("tariff", i, "left"))
        y = p
    need(QMAX * Mu * U ** (j - 1) <= P * j * mu * v[-1][2] ** (j - 1), "cap")


def knot_ok(knot, l, u, R, zcap):
    t, a, g, v, w = knot
    x = max(0, t - 800 * (1 + 2 * zcap))
    need(0 <= t <= T and 0 <= a < 256 * S and 0 <= g <= S, "knot domain")
    need(x * (256 * S + a) ** 128 <= T * (256 * S - a) ** 128, "log")
    need(T * S <= T * g + x * (S + a), "shift envelope")
    for k, r in [(l, v), (u, w)]:
        need(0 <= r and r // S + 2 <= R // 2 + 4 and (R * g) ** 2 <= k * r * r, "shift")


def extend(a, i):
    return a[0] if i < 0 else a[i] if i < len(a) else a[-1] + U * (i - len(a) + 1)


def pack(row, R):
    return int.from_bytes(
        b"".join(
            extend(row, i).to_bytes(BITS // 8, "little")
            for i in range(-(R // 2) - 4, len(row) + R // 2 + 3 + 1)
        ),
        "little",
    )


def shape(a, R, J):
    need(len(a) == 2 * J + 1 and min(a) >= 0 and a[-1] >= J * U, "endpoints")
    slopes = [0] + [y - x for x, y in zip(a, a[1:])] + [U]
    need(slopes == sorted(slopes), "convexity")
    need((a[-1] + (R + 10) * U) < 2**54, "ordinate size")


def shifted(a, R, v, k):
    # Twice S^2 times the translated value, measured from the tangent.
    # The control ordinate itself is scaled by R U.
    d, r = divmod(v, S)
    z = S - r
    out = []
    for i in range(len(a) + R // 2 + 3):
        l, c, h = (extend(a, i + q) for q in (-1, 0, 1))
        u, w, x, y = (extend(a, i - d + q) for q in (-2, -1, 0, 1))
        L = r * r * u + (S * S + 2 * r * z) * w + z * z * x
        H = r * r * w + (S * S + 2 * r * z) * x + z * z * y
        m0 = L + S * (r * (w - u) + z * (x - w))
        m1 = H - S * (r * (x - w) + z * (y - x))
        out.extend(
            [
                k * (L - S * S * (l + c) + 2 * v * S * (c - l)),
                k * (max(m0, m1) - 2 * S * S * c + v * S * (h - l)),
            ]
        )
    return out


def twice(a, R):
    return [
        u
        for i in range(len(a) + R // 2 + 3)
        for u in (extend(a, i - 1) + extend(a, i), 2 * extend(a, i))
    ]


def panel(l, u, R, prices, k0, k1, abc):
    w = k1[0] - k0[0]
    need(w > 0, "elapsed ticks")
    den = 16 * l * u
    num = den + (u - l) ** 2
    denom = 6 * R * U * S * S * den
    a, b, c = [twice(row, R) for row in abc]
    need(all(x <= y <= z for x, y, z in zip(a, b, c)), "nonnegative derivatives")
    for k, z in [(l, 3), (u, 4)]:
        left = [shifted(row, R, k0[z], k) for row in abc]
        right = [shifted(row, R, k1[z], k) for row in abc]
        for j in range(4):
            for i, (x, y, z) in enumerate(zip(a, b, c)):
                q = num * ((3 - j) * left[min(2, j)][i] + j * right[max(0, j - 1)][i])
                d = 2 * ((3 - j) * (y - x) + j * (z - y))
                if q <= 0:
                    continue
                need(P * q <= denom * QMAX, "largest argument")
                limit = T * S * S * den * P * d
                for p, fee, _ in prices:
                    if w * p * q > limit + w * denom * fee:
                        raise ArithmeticError(("spline", k, k0, k1, j, i, p))


def total(data, knots, R):
    # Bound the sum of all positive increases of the time derivative.
    n = len(knots) - 1
    prices = []
    total = 0
    d = 0
    v = None
    for m in range(n):
        h = knots[m + 1][0] - knots[m][0]
        for j in range(2):
            row = [
                2 * T * (b - a) for a, b in zip(data[2 * m + j], data[2 * m + j + 1])
            ]
            if v is None:
                p = 0
            else:
                p = max(
                    0,
                    ceiling(
                        max((a * d - b * h) * S for a, b in zip(row, v)), R * U * d * h
                    ),
                )
            total += p
            prices.append(total)
            d = h
            v = row
    return total, prices


def fee_bound(l, j, mu):
    return F(mu, Mu) * prod(F(M * (l + i), l * (M - i)) for i in range(j))


def compare(l, u, j, R, J, mu, b, a):
    e = sqfloor(S * S * M, u * (M + u))
    d = ceilroot(u) * S // M
    need(d * M == ceilroot(u) * S, "normalization")
    s = sqfloor(S * S * M, M + u)
    target = (
        F(15265, 100000)
        + F(1175, 10000) * F(e, S)
        - F(15, 1000) * F(e, S) ** 2
        - F(1, 10) * F(e * d, S * S)
        - F(103, 1000) * F(d, S) ** 2
    )
    lower = int(S * target * s / S)
    rate = S - (lower * sqfloor(S * S, u) // S)
    bill = fee_bound(l, j, mu)
    need(0 < lower and 0 <= rate <= S, "loss domain")
    init = F(a[J - 1] + 6 * a[J] + a[J + 1], 8 * R * U)
    net = init + F(b, M * S) + bill * F(rate, S)
    gap = F(lower, S) - net
    return gap, lower, rate, init, bill


def check(params, encode_only=False):
    l, u, j, R, J, n, mu, prices, knots, data = params
    need(
        5 <= l <= u <= 4449
        and 2 <= j <= M
        and R >= 2
        and 1 <= J
        and 2 * J + 1 <= 4 * R,
        "domain",
    )
    need(n > 0 and len(knots) == n + 1 and len(data) == 2 * n + 1, "row counts")
    prices_ok(j, mu, prices)
    need(knots[0][0] == 0 and knots[-1][0] == T, "time domain")
    for h in knots:
        knot_ok(h, l, u, R, ceilroot(u))
    for a, b in zip(knots, knots[1:]):
        need(a[0] >= 800 * (1 + 2 * ceilroot(u)) or b[2] == S, "transition at zero")
    for a in data:
        shape(a, R, J)
    if not encode_only:
        for m in range(n):
            panel(l, u, R, prices, knots[m], knots[m + 1], data[2 * m : 2 * m + 3])
    b, v = total(data, knots, R)
    gap, lower, rate, root, bill = compare(l, u, j, R, J, mu, b, data[-1])
    need(gap > F(1, 500), "normalized gap")
    return gap, b, v, lower, rate, root, bill


def certified_margin(result):
    _, b, _, lower, rate, height, bill = result
    root, fee = ceiling(S * height), ceiling(S * bill)
    margin = F(lower - root, S) - F(b, M * S) - F(fee * rate, S * S)
    need(margin > F(1, 500), "rounded comparison")
    return margin


def verify_all(folder):
    expected = {f"solver{i}.txt" for i in range(30)}
    need({f.name for f in folder.glob("*.txt")} == expected, "files in data directory")
    prev, total = 4, 0
    values = []
    print("l u j R J intervals loss rate root fee variation floor(1000000*sigma)")
    for i in range(30):
        a = read(folder / f"solver{i}.txt")
        need(a[0] == prev + 1, "capacity gap or overlap")
        prev = a[1]
        total += a[5]
        result = check(a)
        _, b, _, lower, rate, root, bill = result
        margin = certified_margin(result)
        values.append(margin)
        print(
            *a[:6],
            lower,
            rate,
            ceiling(S * root),
            ceiling(S * bill),
            b,
            int(S * margin),
            flush=True,
        )
    need(prev == 4449 and total == 1090, "last endpoint or interval total")
    need(
        min(values) == F(2258569792, 10**12) and values.index(min(values)) == 26,
        "least margin",
    )
    print("30 bands with", total, "time intervals")
    print("Least margin at 2891--3440", min(values))


if __name__ == "__main__":
    base = Path(__file__).resolve().parent
    verify_all(base / "data")
    run_path(str(base / "ends.py"), run_name="__main__")
