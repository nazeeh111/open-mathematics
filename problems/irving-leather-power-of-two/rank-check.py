"""Rational constants and direct finite checks for the two rank results."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("use an interpreter with assertions enabled")


def c(s):
    return 2*(s*s-1)//3


def constants():
    q = Q(1, 2)
    z = 1+q*q

    def R(e):
        assert e % 2 == 0
        return (1-q*q)**(-e//2)

    def tau(e):
        assert e % 2 == 0
        return (1-q**4)**(-e//2)

    x = q*q
    assert 5*q**3 <= 1
    assert Q(1, 2) >= (2*z**2-Q(3, 2))*x**2 + x**3*R(4)
    assert 4*x*(z**2-1) + 4*x*x*(R(4)-z**2) <= Q(3, 4)
    for h in (4, 8, 16):
        nu = 2 if h == 4 else 1
        a = R(2*h)*q**(c(h)+2)*(h+h*(2*h+1)*R(4*h+4))/z**3 + q**(2*c(h)+2)
        b = (h*h*q**((h*h+2)//3)*R(5*h)/(2*nu*z**3)
             + h**3*q**(h*h)*R(6*h)/z**4 + h*q**(h*h))
        g = 4*h*h*q**((2*h*h+4)//3)*R(4*h) + q*q
        assert a < Q(26, 100) and b < Q(59, 100) and g < Q(41, 100)
        assert 8*R(6*h)*q**(h*h) < 1
        if h == 4:
            print("large-block endpoint checks", *(ceiling(v) for v in (a,b,g)))

    for s in (2, 4, 8, 16):
        E = (5*s*s+4)//3
        Y = z*z+2*q**6+q**8+2*q**10+q**12 if s == 2 else R(2*s)
        K = q**c(s)*R(s)/z
        K1 = q**(s*s+c(s))*tau(2*s)*R(2*s)
        assert K >= K1 >= 2*q**c(2*s)*R(2*s)/z
        f = 2*Y*max(q*q*K*K1, q**3*K**3)/q**(2*c(s)+2)
        a = s*(s-1)*Y*q**(4-E)*K**3
        b = 2*s*s*Y*max(q**(4-E)*K*K*K1, q**(6-E)*K**4)
        ab = (a+b)/(z*z) if s == 2 else max((a+b)/2,b) if s == 4 else a+b
        linked = 4*s*Y*q*q*K1*K1/q**c(2*s)
        if s == 2:
            linked /= 4*z
        assert max(f, ab, linked) < (Q(93,100) if s < 8 else Q(1,100))
        if s >= 8:
            assert 5*R(6*s)*tau(4*s)*q**(s*s) < 1
        print("charges", s, *(ceiling(v) for v in (f,ab,linked)))

    last = Q(0)
    total = [Q(0)]*4
    for j in range(1,49):
        v = Q(j,48)
        t = 2*v/(1+v*v)
        D = max(Q(7,6), 1+v*v)
        V = max(D, 1+t*D*D/4)
        u, k = t*D, V*V/5
        assert last < t <= 1 and Q(7,6) <= D <= V <= 2
        assert 1/D + max(t*u, u/2, k)/4 <= 1
        assert 1+D*max(u,k)/4 <= V
        row = (u*u*D/2, D*k, t*D*u**3/4, t*D*k*max(1,u)/2)
        for i, r in enumerate(row):
            total[i] += (t-last)*r
        last = t
    assert last == 1
    assert all(a < Q(b,1000) < Q(49,50)*Q(7,16)
               for a,b in zip(total, (421,400,218,144)))
    print("singleton right sums", *(ceiling(v) for v in total))


def ceiling(r):
    """All printed decimals are rounded upwards at nine places."""
    return "0."+str((10**9*r.numerator+r.denominator-1)//r.denominator).zfill(9)


def polynomial(n, moves):
    """Process an event only after all predecessors on its actors."""
    a = [0]*(n*(n-1)+1)

    def extend(j, live, degree):
        while j < len(moves) and live:
            mask = moves[j]
            if mask & live == mask:
                extend(j+1, live, degree+mask.bit_count())
            live &= ~mask
            j += 1
        a[degree] += 1

    extend(0, (1 << n)-1, 0)
    return tuple(a)


def canonical(n):
    return [(1 << i) | (1 << (i ^ (j-1) ^ j))
            for j in range(1,n) for i in range(n) if i < i ^ (j-1) ^ j]


def direct(men, women):
    """Blocking test from the full lists, independent of the history."""
    n = len(men)
    ids = range(n)
    assert all(sorted(row) == list(ids) for row in (*men, *women))
    score = [0]*(n*(n-1)+1)
    stable = []
    for mu in permutations(ids):
        if not any(women[w].index(i) < women[w].index(mu.index(w))
                   for i in ids for w in men[i][:men[i].index(mu[i])]):
            score[sum(men[i].index(w) for i, w in enumerate(mu))] += 1
            stable.append(mu)
    return tuple(score), stable


def check(p, ref, n):
    if p == ref:
        return None
    j = next(i for i, (a,b) in enumerate(zip(p,ref)) if a != b)
    assert j <= c(n) and p[j] < ref[j]
    # f=2(ref-p)-q^c_n equals (1-2q) times the prefix
    # of the d-series, plus its final term.
    d = 0
    for i, (a,b) in enumerate(zip(p,ref)):
        d = 2*d + 2*(b-a) - (i == c(n))
        assert d >= 0
    return j


def four():
    n = 4
    ids = range(n)
    canonical_poly = polynomial(n, canonical(n))
    counts = Counter()

    def visit(moves, men, women):
        p = polynomial(n, moves)
        lists = [row+[i for i in ids if i not in row] for row in men]
        columns = [row[::-1]+[i for i in ids if i not in row] for row in women]
        ordinary, _ = direct(lists, columns)
        assert p == ordinary
        j = check(p, canonical_poly, n)
        counts[-1 if j is None else j] += 1
        for r in range(2,n+1):
            for t in permutations(ids,r):
                if t[0] != min(t):
                    continue
                edges = [(i,men[b][-1]) for i,b in zip(t,t[1:]+t[:1])]
                if any(w in men[i] for i,w in edges):
                    continue
                for i,w in edges:
                    men[i].append(w)
                    women[w].append(i)
                visit(moves+[sum(1 << i for i in t)], men, women)
                for i,w in edges:
                    men[i].pop()
                    women[w].pop()
    visit([], [[i] for i in ids], [[i] for i in ids])
    assert sum(counts.values()) == 1859 and counts[-1] == 48
    print("order four, first differences (-1 denotes equality)", sorted(counts.items()))


def controls():
    for n in (2,4,8,16):
        moves = canonical(n)
        z = polynomial(n,moves)
        assert z == z[::-1]
        assert check(polynomial(n,moves[:-1]),z,n) == c(n)
        print("order", n, "mass", sum(z), "last deletion degree", c(n))
        if n == 8:
            sample = json.loads(Path("schedules/best.json").read_text())
            score, family = direct(sample["men"],sample["women"])
            assert score == z
            assert sorted(family) == sorted(map(tuple,sample["stable_matchings"]))
            print("order eight, even degrees", z[::2])
            counts = Counter()
            for line in Path("braid-splice-histories.txt").read_text().splitlines():
                seq = list(map(int,line.split()[2:]))
                assert sum(m.bit_count() for m in seq) == 56
                for word in (seq,seq[::-1]):
                    j = check(polynomial(n,word),z,n)
                    counts[-1 if j is None else j] += 1
            print("order eight, both orientations of the catalog", sorted(counts.items()))


if __name__ == "__main__":
    constants()
    four()
    controls()
