"""Test the two exchange rules on actual Williams rank permutations.

The small parameters deliberately expose endpoints and the removed rank.
The tests do not extrapolate the asymptotic existence theorem.
"""
from math import cos, sin, pi, sqrt, floor
from random import Random

ALPHA = (1-1/sqrt(3))/2


def base(p):
    r = int(p*ALPHA+0.5)
    a = [(4*x+2*r+1) % (4*p) for x in range(p)]
    raw = [(min(y, 4*p-y)-1)//2 for y in a]
    sign = [1 if y < 2*p else -1 for y in a]
    assert raw[0] == r and sorted(raw) == list(range(p))
    assert len({(sign[x]*(1-2*(raw[x] % 2))) for x in range(p)}) == 1
    comp = [z-(z > r) for z in raw]
    assert sorted(comp[1:]) == list(range(p-1))
    return r, raw, comp, sign


def costs(Q):
    p = len(Q)
    return [sum(abs(Q[x]-Q[h*x % p]) for x in range(1, p))
            for h in range(2, p)]


def latin(p, Q):
    rows = [[Q[i*j % p] for j in range(1, p)] for i in range(1, p)]
    ranks = list(range(p-1))
    assert all(sorted(v) == ranks for v in rows+list(zip(*rows)))
    D = costs(Q)
    assert all(d % 2 == 0 for d in D)
    assert 3*sum(D) == (p-2)*(p-1)*p
    for i, row in enumerate(rows, 1):
        rec = [sum(abs(a-b) for a, b in zip(row, other))
               for other in rows[:i-1]]
        assert rec == [D[j*pow(i, -1, p) % p-2] for j in range(1, i)]
    return len(rows)*(len(rows)-1)//2


def verify_swaps():
    rng = Random(26308322)
    total = tests = count = expectation = 0
    for p in (3, 5, 7, 11, 17, 23, 29, 41, 59, 89):
        r, raw, comp, sign = base(p)
        D = costs(comp)
        for c in range(2, p):
            if c == p-1:
                value = p-1+2*r*(p-2-r)
            else:
                overlap = sum(c*x % p <= r for x in range(1, r+1))
                value = (p*p-1)//3-2*r+2*overlap
            assert D[c-2] == value
        for rep in range(14):
            size = rng.randrange(1, p+1)
            cuts = sorted({0, p, r, r+1, *range(0, p, size)})
            Q = comp.copy()
            selected = set()
            by_rank = {z: x for x, z in enumerate(raw)}
            for lo, hi in zip(cuts, cuts[1:]):
                if lo == r:
                    continue
                edges = []
                if (lo+rep) % 3 == 1:
                    gap = 2*rng.randrange(-3, 4)+1
                    for i in range(lo, hi):
                        if sign[by_rank[i]] > 0 and lo <= i+gap < hi:
                            edges.append((by_rank[i], by_rank[i+gap]))
                else:
                    d = rng.randrange(1, max(2, p//6))
                    nu = rng.randrange(1, p)
                    root = complex(cos(2*pi*nu/p), sin(2*pi*nu/p))
                    # A small amplitude keeps all edge probabilities legal.
                    g = d*abs(1-root**(-d))/40
                    W = [2*(g*root**x/(1-root**(-d))).real for x in range(p)]
                    par, threshold = rng.randrange(2), rng.random()
                    for x in range(1, p-d):
                        y = x+d
                        if not (lo <= raw[x] < hi and lo <= raw[y] < hi and
                                raw[y]-raw[x] == 2*d*sign[x] and sign[y] == sign[x]):
                            continue
                        assert (x//d) % 2 != (y//d) % 2
                        assert 0 <= 0.5+W[x]/d <= 1
                        assert abs(W[x]-W[(x-d) % p]-2*g*cos(2*pi*nu*x/p)) < 1e-9
                        expectation += 1
                        if (x//d) % 2 == par and threshold <= 0.5+W[x]/d:
                            edges.append((x, y))
                for x, y in edges:
                    assert x != y and x not in selected and y not in selected
                    selected.update([x, y])
                    assert raw[y]-raw[x] == comp[y]-comp[x]
                    Q[x], Q[y] = Q[y], Q[x]
                    count += 1
            total += latin(p, Q)
            tests += 1
    print(f"Latin tables={tests} exchanges={count} ordinary pairs={total}"
          f" eligible steps={expectation}")
    assert count and expectation


if __name__ == "__main__":
    verify_swaps()
