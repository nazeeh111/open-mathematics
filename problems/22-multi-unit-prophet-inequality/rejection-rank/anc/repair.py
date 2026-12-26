"""Exact minimum distance to an independent rejection-rank repair, k=5, N=29."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parent
lib = run_path(str(base / "flow.py"))
count, deriv = lib["count"], lib["deriv"]
K, N, M = 5, 29, 24
lo, hi = [F(lib[s], lib["Q"]) for s in ("LOW", "HIGH")]
eps = F(1, 10**13)
D = 10**16
L = F("0.2514")
R = F("0.2524")
a = F("0.00122339")
b = F("0.00122340")
at = F("0.25184313")
cut = (1, 4, 7, 10, 13)


def cap(x):
    p, q = x.as_integer_ratio()
    return F(count(N - 1, p, q), q ** (N - 1))


def tangents(lines, gap, portions):
    # For each affine piece compare with the supporting line to the
    # benchmark at the point of nearest slope (up to 10^-16).
    n = N - 1
    total = 0
    for left, right, c, z in lines:
        if left == right:
            continue
        assert 0 <= left <= right <= 1
        for t, u in portions:
            low, high = max(left, t), min(right, u)
            if low >= high:
                continue
            target = (z - gap) / hi
            i, j = int(low * D), -int(-high * D // 1)
            # j rounds upward
            while j - i > 1:
                h = (i + j) // 2
                if deriv(n, h, D) * target.denominator > target.numerator * D ** (
                    n - 1
                ):
                    i = h
                else:
                    j = h
            q = max(low, min(high, F(i, D)))
            p, v = q.as_integer_ratio()
            value = cap(q)
            slope = F(deriv(n, p, v), v ** (n - 1))
            for x in (low, high):
                slack = c + z * x - hi * (value + (x - q) * slope) - gap * x
                if slack < 0:
                    raise ArithmeticError("tangent", low, high, float(slack), float(x))
            total += 1
    return total


def envelope(items, f, c=F()):
    prev = F()
    z = f + sum(y + r for y, r in items)
    for h, y, r in sorted((y / (y + r), y, r) for y, r in items):
        assert 0 < y and 0 < r
        yield prev, h, c, z
        c += y
        z -= y + r
        prev = h
    yield prev, F(1), c, z


def data():
    W, x, y, f = lib["bracket"]()
    return [F(u, W) for u in x], [F(u, W) for u in y], F(f, W)


def lines(x, y, f, profile):
    # profile gives probabilities for ranks counted back from the end.
    assert len(profile) == M and sum(profile) == 1 and min(profile) >= 0
    t = [F()]
    for v in profile:
        t.append(t[-1] + v)
    items = []
    for j in range(K):
        for c in range(1, M):
            i = j * M + c - 1
            Y = (1 - t[c]) * y[i] + t[c + 1] * y[i + 1]
            Z = (1 - t[c]) * (x[i] - y[i]) + t[c] * (x[i + 1] - y[i + 1])
            items.append((Y, Z))
    return items, f + t[1] * sum(y[j * M] for j in range(K))


def effect(x, y, f, cut=cut):
    # Score intercept and slope for a fixed deterministic deletion rank.
    pairs = []
    for d in range(1, M + 1):
        xys, F0 = lines(x, y, f, [F(int(i == d)) for i in range(1, M + 1)])
        A = F()
        B = F0
        for i, (v, u) in enumerate(xys):
            if i % (M - 1) + 1 <= cut[i // (M - 1)]:
                B += v + u
            else:
                A += v
        pairs.append((A, B))
    return pairs


def certify():
    x, y, f = data()
    pairs = effect(x, y, f)
    assert len(set(pairs[14:])) == 1
    # For the last ten reversed indices the projected score of this
    # comparator is identically the same linear functional.
    err = 1200 * eps
    for q in (L, R):
        z = [c + d * q for c, d in pairs]
        assert min(z[:1] + z[2:]) - z[1] > 2 * err
        assert z[14] - max(z[:14]) > 2 * err
    uniform = [F(1, M)] * M
    z = [c + d * at for c, d in pairs]
    s = sum(z) / M
    assert s + err < (lo - F(3, 100000)) * cap(at)
    assert s + (z[14] - z[1]) * a + err < lo * cap(at)
    print("Failure under uniform deletion, ratio shortfall above 0.00003")
    print("Strictly worst reversed rank 2, best reversed ranks 15 through 24")
    print("All independent laws with distance at most", a, "fail")
    L2, R2 = F("0.2494"), F("0.2504")
    test = F("0.249948")
    cut2 = (1, 4, 7, 10, 14)
    other = effect(x, y, f, cut2)
    for q in (L2, R2):
        v = [c + d * q for c, d in other]
        assert len(set(v[15:])) == 1 and v[14] + 2 * err < v[15]
    vu = [c + d * test for c, d in other]
    intervals = 0
    for delta in (a, b):
        assert sum(vu) / M + delta * (
            vu[15] - vu[1] + F("0.630") * (vu[14] - vu[15])
        ) + err < lo * cap(test)
        for d in range(16, M + 1):
            for share in (F(), F("0.629"), F("0.630")):
                profile = uniform.copy()
                profile[1] -= delta
                profile[14] += delta * share
                profile[d - 1] += delta * (1 - share)
                items, force = lines(x, y, f, profile)
                box = []
                for i, (v, w) in enumerate(items):
                    # Enclose the coordinates of every optimal flow.
                    v0, w0 = F(v * D // 1, D) - 3 * eps, F(w * D // 1, D) - 5 * eps
                    v1, w1 = v0 + 6 * eps, w0 + 10 * eps
                    box.append((v0, w0))
                    for low, high, active in ((L, R, cut), (L2, R2, cut2)):
                        if i % (M - 1) + 1 <= active[i // (M - 1)]:
                            assert (1 - high) * v0 > high * w1
                        else:
                            assert (1 - low) * v1 < low * w0
                force = F(force * D // 1, D) - 7 * eps
                parts = [(0, L2), (R2, L), (R, 1)]
                if delta == b:
                    parts.append((L, R))
                if share <= F("0.629"):
                    parts.append((L2, R2))
                intervals += tangents(envelope(box, force), F(1, 10**10), parts)
    print("Verified 54 profiles on", intervals, "intervals")
    print("Maximal share to reversed rank 15 strictly between 0.629 and 0.630")
    print("Minimum total variation is strictly between", a, "and", b)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    certify()
