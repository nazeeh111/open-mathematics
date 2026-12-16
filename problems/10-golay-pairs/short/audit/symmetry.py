"""Compare symmetry, quotient and seed tests on binary Golay pairs.

Use the base rows generated in division/first by bases.cpp or any
whitespace-separated file with two sign strings per line containing
all ordered pairs of lengths 2, 4, 10, 20 and 26.
"""
from collections import Counter, defaultdict
from itertools import product
from math import gcd
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def read(s):
    assert set(s) <= {"+", "-"}
    return tuple(1 if c == "+" else -1 for c in s)


def valid(x, y):
    n = len(x)
    return len(y) == n and set(x + y) <= {1, -1} and all(
        sum(x[i] * x[i+j] + y[i] * y[i+j] for i in range(n-j)) == 0
        for j in range(1, n))


def descend(f, d):
    """Return the number of successful steps and the final column."""
    x, y = f
    a, b = dict(enumerate(x)), dict(enumerate(y))
    steps = 0
    while len(a) > d:
        t = max(a) + min(a)
        if {t-i for i in a} != set(a):
            break
        l = {i: a[i]-b[t-i] for i in a}
        r = {i: b[i]+a[t-i] for i in a}
        assert all(u in (-2, 0, 2) for u in (*l.values(), *r.values()))
        old = len(a)
        a, b = ({i: u//2 for i, u in row.items() if u} for row in (l, r))
        assert a.keys() == b.keys() and old == 2*len(a)
        steps += 1
    # Reconstruct all determinant and norm coefficients over the integers.
    det, gram = Counter(), Counter()
    for i in a:
        for j in range(len(x)):
            det[i+j] += b[i]*x[j]-a[i]*y[j]
        for j in a:
            gram[j-i] += a[i]*a[j]+b[i]*b[j]
    assert not any(k % d for k in det.values())
    assert gram == Counter({0: 2*len(a)})
    return steps, a, b


def frac(x, y, p):
    """The ratio y/x as a formal series, through 2*n terms."""
    r = []
    n = len(x)
    for i in range(2*n):
        c = y[i] if i < n else 0
        c -= sum(x[k]*r[i-k] for k in range(1, min(i+1, n)))
        r.append((c*x[0]) % p)
    return bytes(r)


def keys(f, p):
    a, b = f
    # Equality of the first 2*n terms distinguishes ratios of
    # polynomials of degree at most n-1 by cross multiplication.
    return frac(a, b, p)


def compose(left, right):
    x, y = left
    c, e = right
    u = [(a-b)//2 for a, b in zip(x, y[::-1])]
    v = [(a+b)//2 for a, b in zip(y, x[::-1])]
    return (tuple(k*a-l*b for k, l in zip(c, e) for a, b in zip(u, v[::-1])),
            tuple(k*b+l*a for k, l in zip(c, e) for a, b in zip(u[::-1], v)))


def extend(pairs, n):
    out = pairs[n]
    for r in sorted(list(pairs)):
        if r >= n or n % r or n//r not in pairs:
            continue
        for left, right in product(pairs[r], pairs[n//r]):
            x, y = compose(left, right)
            for a, b in product((x, x[::-1]), (y, y[::-1])):
                out.add((a, b))
                out.add((b, a))


def check(pairs, n, d):
    seed = {keys(f, d) for f in pairs[2*d]}
    assert len(seed)*4 == len(pairs[2*d])
    steps = Counter()
    reps = {}
    for f in pairs[n]:
        assert valid(*f)
        k, a, _ = descend(f, d)
        steps[k] += 1
        # Compress a dilated seed by restricting to one residue
        # class. Every class has to produce the same ratio.
        found = []
        for h in range(1, n//(2*d)+1):
            if n % (2*d*h):
                continue
            ratios = {keys((f[0][i::h], f[1][i::h]), d)[:4*d] for i in range(h)}
            if len(ratios) != 1 or not ratios <= seed:
                continue
            # The first 4*d terms above only identify the candidate.
            # Check its remaining terms through the full product degree.
            num = next(iter(ratios))
            if num not in reps:
                for x, y in pairs[2*d]:
                    if keys((x,y), d) == num:
                        reps[num] = (x, y)
                        break
            u, v = reps[num]
            for i in range(h):
                X, Y = f[0][i::h], f[1][i::h]
                if any(sum(X[t-j]*v[j]-Y[t-j]*u[j]
                           for j in range(max(0, t-len(X)+1), min(t+1, len(u)))) % d
                       for t in range(len(X)+len(u)-1)):
                    break
            else:
                found.append(h)
        assert len(found) <= 1
        assert (len(a) == d) == bool(found)
        if found:
            assert gcd(*(i-min(a) for i in a)) == found[0]
    print("n", n, "d", d, "steps", dict(sorted(steps.items())), flush=True)
    return steps


if __name__ == "__main__":
    pairs = defaultdict(set)
    with open(sys.argv[1]) as records:
        for line in records:
            x,y = map(read, line.split())
            if len(x) in (2,4,10,20,26):
                pairs[len(x)].add((x,y))
    sizes = {2: 8, 4: 32, 10: 128, 20: 1088, 26: 64}
    assert {k:len(v) for k,v in pairs.items()} == sizes
    extend(pairs, 40)
    extend(pairs, 52)
    assert len(pairs[40]) == 9728 and len(pairs[52]) == 512
    assert check(pairs, 20, 5) == Counter({1:576, 2:512})
    assert check(pairs, 40, 5)[3] == 3072
    assert check(pairs, 52, 13)[2] == 256
