"""Rational checks and independent word counts for joins.tex. No solver required."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def multipliers():
    cases = []
    for k in range(1, 16):
        for h in range(2*k, 107*k//30+1):
            def lam(i):
                if i < 2 or 2*i > h:
                    return 0
                if (h, i) == (16, 6):
                    return F(5, 24)
                return max(F(0), F(47, 60)-(F(h, i-1)-2)/2)
            m = (9*h+15)//16
            x = F(h, k)-2
            d = (1-x/2)**2-x/(4*k)
            b = 1-lam(k+1)*x*x
            gap = 2*(m-k+1)*b-(k+1)*(1-lam(k)*d)
            assert b >= F(7, 10) and gap > 0
            assert 0 <= lam(k)*d <= F(4, 5)
            cases.append((gap, h, k))
    assert min(cases) == (F(11, 1440), 16, 6)
    print("finite", len(cases), "minimum gap", *min(cases))
    # The difference in each identity has degree at most four.
    for x in map(F, range(5)):
        u = F(47, 60)-x/2
        a = (1-x/2)**2
        l = F(1, 4)+9*x/8
        y = 1-u*x*x
        p = l*y-1+u*a
        q = (2-l)*y-17*(2+x)*a/30-17*u*x/64
        assert p == (x-F(2, 3))**2*(90*x*x-21*x+12)/160
        z = x-F(3, 4)
        assert 522240*(p+q/17) == (z*z*(276480*x*x+4096*x+17136)
                                     +65280*z*z+15088*z+1309)
    assert 21**2 < 4*90*12 and 15088**2 < 4*65280*1309
    assert (F(47, 60)-F(47, 90))*F(47, 45)**2 < F(3, 10)
    # Sharpness examples averaged over all orientations.
    for k in range(2, 201):
        m = 3*k//2-1
        def mean(j):
            return sum(F(factorial(m)*comb(l-1, j-1),
                         factorial(m-l)*2**(l-j)) for l in range(j, m+1))
        assert mean(k) < mean(k-1)
    print("quartics 2 sharpness expectations 199")


def tournaments(n):
    pairs = list(combinations(range(n), 2))
    for code in range(1 << len(pairs)):
        g = [0]*n
        for b, (i, j) in enumerate(pairs):
            if code >> b & 1:
                i, j = j, i
            g[i] |= 1 << j
        yield g


def lists(g):
    # Every nonempty ordered tuple appears once as a word with dividers.
    n = len(g)
    for size in range(1, n+1):
        for w in permutations(range(n), size):
            forced = sum(1 << i for i in range(size-1)
                         if not (g[w[i]] >> w[i+1] & 1))
            extra = ((1 << (size-1))-1) ^ forced
            mask = extra
            while True:
                pos = [0]+[i+1 for i in range(size-1)
                           if (mask | forced) >> i & 1]+[size]
                yield tuple(w[i:j] for i, j in zip(pos, pos[1:]))
                if mask == 0:
                    break
                mask = (mask-1) & extra


def square(g):
    n = len(g)
    balance, h, end = Counter(), Counter(), Counter()
    for paths in lists(g):
        d = tuple(p[0] for p in paths)
        e = tuple(p[-1] for p in paths)
        k = len(d)
        m = sum(map(len, paths))
        h[k, m] += 1
        end[k, m, e[0]] += 1
        if d != tuple(sorted(d)):
            continue
        support = sum(1 << x for p in paths for x in p)
        singles = [s for s, t in zip(d, e) if s == t]
        a = lambda v: sum(g[v] >> x & 1 for x in d)
        b = lambda v: sum(g[x] >> v & 1 for x in e)
        j = sum(a(x) for x in e)
        balance[k, support] += 2*(j+len(singles))-k*(k+1)
        if k > 1:
            balance[k-1, support] += sum((a(v)-b(v))**2 for v in singles)
    assert all(t == 0 for t in balance.values())
    h[0, 0] = 1
    for k in range(1, n+1):
        w = [0]*n
        a, c = 0, 0
        for m in range(n, -1, -1):
            a += h[k, m]
            c += h[k-1, m]
            assert (k+1)*a >= 2*(n-k+1)*c
            for i in range(n):
                w[i] += end[k, m, i]
                total = w[i]*(1+g[i].bit_count())
                assert total <= a
                if k == 1 and g[i]:
                    assert total < a
    return len(balance), sum(h.values())-1


def exterior(g):
    # One prescribed support (all vertices), all two-colorings.
    n = len(g)
    count = Counter()
    fail = Counter()
    for paths in lists(g):
        if sum(map(len, paths)) != n or any(len(p) < 2 for p in paths):
            continue
        k = len(paths)
        starts = sum(1 << p[0] for p in paths)
        ends = sum(1 << p[-1] for p in paths)
        left = (1 << n)-1-starts-ends
        t = left
        while True:
            count[k, t | starts] += 1
            fail[k, t | starts] += (g[paths[-1][-1]] >> paths[0][0]) & 1
            if not t:
                break
            t = (t-1) & left
    checked = 0
    for (k, a), v in count.items():
        if k < 2 or n > 4*k:
            continue
        x = F(n, k)-2
        assert ((1-x/2)**2-x/(4*k))*v <= (
            (F(n, k-1)-2)**2*count[k-1, a]+F(5, 2)*fail[k, a])
        checked += 1
    return checked


def main():
    multipliers()
    total = lists_seen = equations = 0
    for n in range(1, 6):
        for g in tournaments(n):
            v, cnt = square(g)
            total += 1
            equations += v
            lists_seen += cnt
    print("tournaments", total, "nonempty ordered lists", lists_seen,
          "fixed-support identities", equations)
    g = (46, 224, 74, 146, 71, 28, 41, 117)
    examples = [g]
    for n in (6, 7, 8):
        examples.append(tuple((1 << n)-(1 << (i+1)) for i in range(n)))
    print("exterior tests", sum(exterior(v) for v in examples))


if __name__ == "__main__":
    main()
