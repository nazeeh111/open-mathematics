"""Integer bounds on the optimal coverage and the common occupancy constraints."""

from fractions import Fraction
from math import comb
from pathlib import Path

K = 5
N = 29
M = N - K
C = K * M
Q = 10**40
LOW = 9195336709212166017851353815576491441127
HIGH = LOW + 1


def count(n, x, s):
    return K * s**n - sum(
        (K - j) * comb(n, j) * x**j * (s - x) ** (n - j) for j in range(K)
    )


def deriv(n, x, s):
    return n * sum(comb(n - 1, j) * x**j * (s - x) ** (n - 1 - j) for j in range(K))


def read():
    lines = (
        Path(__file__).with_name("flow.txt").read_text(encoding="ascii").splitlines()
    )
    k, n, s, c = map(int, lines[0].split())
    assert (k, n, s) == (K, N, 10**50) and c > 0
    rows = [list(map(int, line.split())) for line in lines[1:]]
    ids, f, t, d = map(list, zip(*rows))
    assert sorted(ids) == list(range(C)) and len(rows) == C
    assert 0 < f[0] and f == sorted(f) and f[-1] < s
    assert 0 < t[0] and t[-1] < s and t == sorted(t)
    assert d[-1] > 0 and d == sorted(d, reverse=True)
    return s, c, ids, f, t, d


def long_flow(s, ids, f):
    W = s**N
    p = dict(zip(ids, f))
    x, y = [0] * C, [0] * C
    v = [0] * (K - 1) + [W]
    for b in reversed(range(M)):
        for a in reversed(range(K)):
            i = a * M + b
            x[i] = v[a]
            y[i], rem = divmod(p[i] * x[i], s)
            assert not rem
            v[a] -= y[i]
            if a > 0:
                v[a - 1] += y[i]
    forced = sum((a + 1) * z for a, z in enumerate(v))
    assert forced + sum(y) == K * W
    return W, x, y, forced


def bracket(verbose=False):
    s, c, ids, f, t, d = read()
    W, x, y, F = long_flow(s, ids, f)
    base, slope = 0, sum(x) + F
    assert Q * slope >= N * W * LOW
    counts = [count(N, q, s) for q in t]
    for j, i in enumerate(ids):
        base += y[i]
        slope -= x[i]
        tangent = deriv(N, t[j], s)
        for v in (f[j], f[j + 1] if j + 1 < C else s):
            assert Q * (base * s + v * slope) >= s * LOW * (
                counts[j] + tangent * (v - t[j])
            )
    span = [a - b for a, b in zip(d, d[1:] + [0])]
    assert min(span) * 10**6 >= s and c * 10**6 >= s
    run = c * s
    skip, take = [0] * C, [0] * C
    for i, z, b, u in zip(ids, d, span, t):
        skip[i] = run
        take[i] = run + s * z
        run += b * u
    val = [j * run for j in range(K + 1)]
    for b in range(M):
        for j in range(1, K + 1):
            i = (j - 1) * M + b
            val[j] = max(val[j] + skip[i], val[j - 1] + take[i])
    price = N * c * W + sum(a * z for a, z in zip(span, counts))
    # The common normalizer of the objective is W*s.
    assert Q * W * val[-1] < HIGH * s * price
    assert (Q * W * val[-1] - LOW * s * price) * 10**32 < min([c] + span) * s * W * Q
    # Each tangent contact has error at most 10^-32. The horizon
    # second derivative bound is N*(N-1) on the unit interval.
    assert t[0] * 10**17 > s and t[-1] * 10**17 < s * (10**17 - 1)
    cut_error = Fraction(1, 10**32)
    h = Fraction(1, 10**17)
    slope_error = cut_error / h + N * (N - 1) * h / 2
    assert 4 * (cut_error + slope_error) < Fraction(1, 10**13)
    if verbose:
        print("Optimal value bracket over", Q, LOW, HIGH)
        print("Smallest dual increment times", s, min(span))
        print(
            "Dual excess ceiling in units of 10^-45",
            (10**45 * (Q * W * val[-1] - LOW * s * price) + s * s * W * Q - 1)
            // (s * s * W * Q),
        )
    return W, x, y, F


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    bracket(True)
