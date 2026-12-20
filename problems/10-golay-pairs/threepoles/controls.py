"""Start with binary pairs, check the actual lags, and test the necessary conditions."""
from collections import Counter
from math import prod
from pathlib import Path
import sys

from arithmetic import compatible, forward, norm_part, odd, primes
from core import matrix, measures

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from deflate import pair_from_quads, variants, turyn
from dyadicfilters.check import exhaustive
from rational_lattice import extract

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def valuation(n, p):
    assert n > 0
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k


def local(w, p, counts):
    singular = [i for i, x in enumerate(w) if norm_part(x) % p == 0]
    poles = [i for i, x in enumerate(w) if x.denominator % p == 0]
    assert singular[0] < poles[0] <= poles[-1] < singular[-1]
    def mirror(i):
        j = max(t for t in singular if t < i)
        k = min(t for t in singular if t > i)
        return i-j == k-i and all((w[i-d]+w[i+d]).numerator % p == 0
                                  for d in range(1, k-i+1))
    if len(poles) == 1:
        assert mirror(poles[0])
        counts['single'] += 1
    if len(poles) == 2:
        i, j = poles
        interior = [t for t in singular if i < t < j]
        if len(interior) == 1:
            b = valuation(norm_part(w[interior[0]]), p)
            r, s = (valuation(w[t].denominator, p) for t in (i, j))
            assert (r, s, b) != (1, 1, 1)
            if b >= r+s:
                assert mirror(i) and mirror(j)
                counts['double'] += 1
        else:
            counts[f'{len(interior)} interior singularities'] += 1


def signs(n, a, b):
    x, y = ([1-2*((m >> j) & 1) for j in range(n)] for m in (a, b))
    for k in range(1, n):
        assert sum(x[i]*x[i+k] + y[i]*y[i+k] for i in range(n-k)) == 0
    return x, y


def audit(n, a, b, counts):
    x, y = signs(n, a, b)
    w = extract(x, y)
    assert len(w) == n-1 and prod(1+t*t for t in w) == n
    d, c, e = matrix(w, [1]*(n-2))
    assert d == 1
    assert [u+v for u, v in zip(c+[0], [0]+e)] == [t*x[0] for t in x]
    assert [u-v for u, v in zip(c+[0], [0]+e)] == [t*y[0] for t in y]
    s = tuple(abs(t) for t in w if t not in (0, -1, 1))
    assert forward(s) and forward(s[::-1])
    for p in {p for t in s for p in primes(odd(t.denominator))}:
        assert compatible(s, p)
        local(w, p, counts)
    nonzero = sum(t.numerator % 3 != 0 for t in w)
    assert 2**nonzero >= n and pow(2, nonzero, 3) == n % 3
    # The actual internal delays, including zero parameters, are used here.
    for start, stop in [(0, len(w)), (0, 1), (1, len(w)-1)]:
        extra = [abs(t) for t in w[:start]+w[stop:] if t not in (0, -1, 1)]
        weight, one, _, dist = measures(w[start:stop], [1]*(stop-start-1), extra)
        assert one >= weight and dist >= weight
    return sum(odd(t.denominator) > 1 for t in w)


def main():
    ten = pair_from_quads("P P -P Q Q*".split())
    seed = pair_from_quads("P P P Q -P P P -Q -P P -P Q Q*".split())
    two = (0, 2)
    four = turyn(two, two, 2, 2)
    counts = Counter()
    rows = {10: list(exhaustive(10)), 20: list(exhaustive(20)),
            26: sorted(set(variants(seed, 26))),
            52: [turyn(seed, two, 26, 2), turyn(two, seed, 2, 26)],
            100: [turyn(ten, ten, 10, 10)],
            104: [turyn(four, seed, 4, 26), turyn(seed, four, 26, 4)]}
    assert [len(rows[n]) for n in (10, 20, 26)] == [32, 272, 64]
    for n, pairs in rows.items():
        hist = Counter(audit(n, a, b, counts) for a, b in pairs)
        print(n, 'nondyadic counts', sorted(hist.items()))
    print('local tests', sorted(counts.items()))
    assert min(counts[name] for name in ('single', 'double')) > 0
    for n, pairs in rows.items():
        a, b = pairs[0]
        try:
            signs(n, a^1, b)
        except AssertionError:
            continue
        raise AssertionError("flipped first entry passed the lag check")
    print('all controls passed, all six sign changes rejected')


if __name__ == '__main__':
    main()
