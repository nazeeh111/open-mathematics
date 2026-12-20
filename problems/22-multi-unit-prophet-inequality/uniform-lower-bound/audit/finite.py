"""Replay the 1/400 comparison directly in the two known-law problems.

The old proposals supply only thresholds, weights and grid entries.
The --single mode builds both bounds from the shorter record alone.
Words, reported optima and values of the prophet ratio are not used.
All Bellman values and all Bernstein tests below use integers.
"""
from collections import defaultdict
from fractions import Fraction
from gzip import open as compressed
from math import comb, isqrt, lcm
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit("enable assertions")

Q = 10**14


def benchmark(n, k, i, h):
    """h^n times the expected capped binomial count at i/h."""
    return sum(min(k, r)*comb(n, r)*i**r*(h-i)**(n-r) for r in range(n+1))


def upper(k, n, source):
    """Construct an ordinary law, then calculate the two expectations at n."""
    t = source["n"]
    steps = defaultdict(int)
    for point, _, weight in source["dual"]:
        q = Fraction(point)
        assert 0 < q <= 1 and weight > 0
        a, b = q.as_integer_ratio()
        # Round the step to get a new, actual law of integer-valued rewards.
        d = benchmark(t, k, a, b)*source["scale"]
        steps[q] += (Q*weight*b**t+d-1)//d
    h = lcm(*(q.denominator for q in steps))
    atoms = []
    old, value, offline = h, 0, 0
    for q in sorted(steps, reverse=True):
        i = h*q.numerator//q.denominator
        atoms.append((old-i, value))
        value += steps[q]
        offline += steps[q]*benchmark(n, k, i, h)
        old = i
    atoms.append((old, value))
    assert all(p >= 0 and z >= 0 for p, z in atoms)
    assert sum(p for p, _ in atoms) == h and sum(p*z for p, z in atoms) > 0
    # Each row has denominator h^j after j independent observations.
    v = [0]*(k+1)
    f = 1
    for _ in range(n):
        gains = [sum(p*max(0, f*z - v[j] + v[j-1]) for p, z in atoms)
                 for j in range(1, k+1)]
        v = [0]+[h*a+b for a, b in zip(v[1:], gains)]
        f *= h
    assert 0 < v[k] <= offline
    return Fraction(v[k], offline)


def intervals(t, k, source):
    """Recover visit masses for a randomized upper-quantile policy."""
    m, size = t-k, source["scale"]
    p = source["primal"]
    assert m >= 1 and len(p) == k*m and size > 0
    live = {(0, 0): size}
    knots = defaultdict(int)
    stopped = 0
    for time in range(t+1):
        nxt = defaultdict(int)
        for (i, j), total in live.items():
            assert i+j == time and total >= 0
            if i == k or j == m:
                stopped += total
                knots[Fraction(1)] += (k-i)*total
                continue
            yes = p[i*m+j]-(p[i*m+j-1] if j else 0)
            assert 0 <= yes <= total
            nxt[i+1, j] += yes
            nxt[i, j+1] += total-yes
            if yes:
                knots[Fraction(yes, total)] += total
        live = nxt
    assert not live and stopped == size
    c, s, a = 0, sum(knots.values()), Fraction(0)
    for b in sorted(knots):
        assert a < b
        yield a, b, c, s, size
        q = knots[b]*b
        assert q.denominator == 1
        c += q.numerator
        s -= knots[b]
        a = b
    assert s == 0 and c == k*size and a == 1


def blossom(t, k, a, b, h):
    """i trials at b/h, t-i at a/h. Return h^t times their capped means."""
    left = [[1]+[0]*(k-1)]
    for _ in range(t-1):
        prev = left[-1]
        left.append([(h-a)*prev[i]+(a*prev[i-1] if i else 0) for i in range(k)])
    d = benchmark(t, k, a, h)
    yield d
    right = [1]+[0]*(k-1)
    for row in reversed(left):
        # Replacing one a-trial gains b-a times the probability
        # that fewer than k of the other trials succeed.
        prefix = total = 0
        for j, v in enumerate(row):
            prefix += v
            total += prefix*right[k-1-j]
        d += (b-a)*total
        yield d
        right = [(h-b)*right[j]+(b*right[j-1] if j else 0) for j in range(k)]
    assert d == benchmark(t, k, b, h)


def positive(coef, depth=0):
    """de Casteljau subdivision at 1/2, clearing 2^degree on each child."""
    if min(coef) >= 0:
        return 1, depth
    if min(coef[0], coef[-1]) < 0 or depth >= 64:
        raise ValueError("uncertified interval")
    a, b = [], []
    while coef:
        e = len(coef)-1
        a.append(coef[0] << e)
        b.append(coef[-1] << e)
        coef = [x+y for x, y in zip(coef, coef[1:])]
    l, d = positive(a, depth+1)
    r, f = positive(b[::-1], depth+1)
    return l+r, max(d, f)


def cover(t, k, source, bound):
    count = leaves = depth = 0
    for x, y, c, s, size in intervals(t, k, source):
        h = lcm(x.denominator, y.denominator)
        a, b = int(x*h), int(y*h)
        assert 0 <= a < b <= h
        # The affine payoff (c+s*q)/size is compared with bound times
        # the prophet polynomial on the whole interval, including its ends.
        poly = [(c*t*h+s*((t-i)*a+i*b))*h**(t-1)*bound.denominator
                - t*size*d*bound.numerator
                for i, d in enumerate(blossom(t, k, a, b, h))]
        n, e = positive(poly)
        leaves += n
        depth = max(depth, e)
        count += 1
    return count, leaves, depth


def verify_keys(actual):
    """Pin the domain, including the isolated pair and the changes of width."""
    expected = {(3, 6)}
    expected.update((k, t) for t in range(7, 17) for k in range(2, t-2))
    expected.update((k, t) for t in range(17, 22) for k in range(2, t-3))
    expected.update((k, 22) for k in range(2, 18))
    assert len(expected) == 162
    assert actual == expected, (expected-actual, actual-expected)


def selftest():
    # Force both the subdivision and the negative-coefficient rejection path.
    assert positive([1, -1, 1]) == (2, 1)
    try:
        positive([1, -2, 1])
    except ValueError:
        pass
    else:
        raise ArithmeticError("negative polynomial accepted")
    assert list(blossom(4, 2, 0, 3, 3)) == [0, 81, 162, 162, 162]
    # This proposal makes the three-atom uniform law on 0,Q,2Q.
    proposal = {"n": 4, "scale": 81, "dual": [
        (Fraction(j, 3), None, benchmark(4, 2, j, 3)) for j in (1, 2)]}
    assert upper(2, 4, proposal) == Fraction(117, 125)
    assert upper(2, 5, proposal) == Fraction(16, 17)
    assert Fraction(117, 125) < Fraction(16, 17)


def check(root, single=False):
    selftest()
    records = {}
    for stem in ("triangle/certificates", "through20/certificates",
                 "horizon21/supplement", "horizon22/certificates"):
        with compressed(root/(stem+".json.gz"), "rt") as f:
            for r in json.load(f):
                key = r["k"], r["n"]
                assert key not in records
                records[key] = r
    keys = set(records)
    verify_keys(keys)
    try:
        verify_keys(keys.symmetric_difference({(3, 6), (2, 6)}))
    except AssertionError:
        pass
    else:
        raise ArithmeticError("count-preserving substitution accepted")
    if single:
        print("# Both bounds use only the record at T for each pair")
    print("# k T short_lower long_upper intervals pieces max_subdivision_depth")
    for k, t in sorted(records, key=lambda key: key[::-1]):
        n = t+1
        u = upper(k, n, records[k, t])
        if not single and (k, n) in records:
            u = min(u, upper(k, n, records[k, n]))
        # Two upward roundings. The second one is strictly above the radical.
        long_bound = Fraction(-(-u*Q//1), Q)
        d = isqrt(k*Q*Q//(n*(n-k)))+1
        short_bound = long_bound+Fraction(d, Q*400*t)
        assert 0 < u <= long_bound < short_bound
        assert (400*t*(short_bound-long_bound))**2 > Fraction(k, n*(n-k))
        print(k, t, short_bound, long_bound, *cover(t, k, records[k, t], short_bound),
              flush=True)
    print("# Verified 162 independent pairs of upper and lower bounds")


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--single", action="store_true")
    cli.add_argument("root", nargs="?", type=Path,
                     default=Path(__file__).resolve().parents[2]/"ordered-cuts/finite-search")
    options = cli.parse_args()
    check(options.root, options.single)
