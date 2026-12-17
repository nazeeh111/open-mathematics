#!/usr/bin/env python3
"""Small checks for the proof by changes of cut. Only integer arithmetic.

Coefficients are in x, increasing degree first. All comparisons use the
coefficients after x=1+y. Run with Python 3.10 or later, without -O.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb

if not __debug__:
    raise ValueError("Use Python with assertions enabled.")


class P(tuple):
    def __new__(cls, *a):
        a = list(a) or [0]
        while len(a) > 1 and not a[-1]:
            a.pop()
        return super().__new__(cls, a)

    def __add__(self, other):
        b = poly(other)
        result = [0] * max(len(self), len(b))
        for p in (self, b):
            for i, c in enumerate(p):
                result[i] += c
        return P(*result)

    __radd__ = __add__

    def __neg__(self):
        return P(*(-c for c in self))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        b = poly(other)
        result = [0] * (len(self)+len(b)-1)
        for i, a in enumerate(self):
            for j, c in enumerate(b):
                result[i+j] += a*c
        return P(*result)

    __rmul__ = __mul__

    def __pow__(self, n):
        p = P(1)
        for _ in range(n):
            p *= self
        return p

    def shift(self):
        return tuple(sum(c*comb(i, j) for i, c in enumerate(self))
                     for j in range(5))

    def positive(self, strict=False):
        d = self.shift()
        assert len(self) <= 5 and min(d) >= 0 and (not strict or d[0] > 0), self
        return d


def poly(v):
    return v if isinstance(v, P) else P(v)


x = P(0, 1)
t = 1+x
z = t**2-1
eta = z*(2*t**2-1)
goal = P(1, 28, 114, 100, 25)
assert t**4+12*eta == goal == 3*(3*t**2-2)**2-2*t**4


def cycles():
    for size in range(2, 5):
        for group in combinations(range(4), size):
            for tail in permutations(group[1:]):
                yield (group[0],) + tail


def polynomial(word):
    """Transitive closure along the four lines, then all subsets."""
    past = []
    for i, a in enumerate(word):
        q = 0
        for j, b in enumerate(word[:i]):
            if set(a) & set(b):
                q |= (1 << j) | past[j]
        past.append(q)
    return sum((x**s.bit_count() for s in range(1, 1 << len(word))
                if all(not (s & (1 << i) and s & p)
                       for i, p in enumerate(past))), P())


def words(matching=(0, 1, 2, 3), edges=frozenset(), word=()):
    p = polynomial(word)
    if len(word) >= 2:
        assert len(set().union(*map(set, word))) == 4
    yield word, edges, p
    for c in cycles():
        a = list(matching)
        for i, j in zip(c, c[1:]+c[:1]):
            a[i] = matching[j]
        new = frozenset((i, a[i]) for i in c)
        if new & edges or any(i//2 == j//2 for i, j in new):
            continue
        yield from words(tuple(a), edges | new, word+(c,))


def local():
    cases = list(words())
    assert len(cases) == 55
    rows = defaultdict(set)
    counts = Counter()
    compat = set()
    for word, edges, p in cases:
        key = len(word), len(edges), sum(p)
        counts[key] += 1
        for _, other, q in cases:
            if all((i, j ^ 1) not in other for i, j in edges):
                rows[key].add(sum(q))
                compat.add((p, q))
        if len(p) <= 2:
            assert len(word) <= 3
            if len(word) > 1:
                assert len(edges) > 2*len(word)
        assert p in (P(), x, 2*x, 3*x, z, z+x, 2*z)
        if len(word) >= 2 and set(word[-2]).isdisjoint(word[-1]):
            assert sum(map(len, word[-2:])) == 4
            if p[2] == 1:
                assert p in (z, z+x)
                assert len(edges) >= (4 if p == z else 6)
                back = tuple(reversed(word[:-2])) + ((0, 1), (2, 3))
                assert polynomial(back) == p
    for key in sorted(rows):
        print('local', *key, 'words', counts[key], 'opposite', *sorted(rows[key]))
    return compat


# D and its complement are numbered i and 5-i, in lexicographic order.
subsets = list(combinations(range(4), 2))
assert all(set(subsets[i]).isdisjoint(subsets[5-i]) for i in range(6))


def vectors():
    zero = P()
    result = set()
    for v in product((zero, x), repeat=6):
        if all(sum(bool(sum(v[i])) for i, p in enumerate(subsets) if j in p) <= 2
               for j in range(4)):
            result.add(v)
    for i in range(3):
        for a, b in product((zero, x, 2*x, 3*x, z, z+x, 2*z), repeat=2):
            v = [zero]*6
            v[i], v[5-i] = a, b
            result.add(tuple(v))
    return sorted(result)


def potential(v):
    candidates = [z*(v[i]+v[5-i])-v[i]*v[5-i] for i in range(3)]
    value = max(candidates, key=sum)
    for p in candidates:
        (value-p).positive()
        p.positive()
    return value


def transitions(compat):
    all_v = vectors()
    phi = {v: potential(v) for v in all_v}
    chains = [f for f in all_v if all(len(p) <= 2 for p in f)]
    mixed = steps = 0
    for v in all_v:
        for f in chains:
            if all(pair in compat for pair in zip(v, f)):
                (phi[v]-sum(a*b for a, b in zip(v, reversed(f)))).positive()
                mixed += 1
        for i in range(6):
            for s in (z, z+x):
                if (v[i], s) not in compat:
                    continue
                w = [P()]*6
                w[i], w[5-i] = s+v[i], v[5-i]
                if tuple(w) not in phi:
                    continue
                cost = 4 if s == z else 6
                gain = t**2*s + s*v[5-i] + phi[tuple(w)] - phi[v]
                (cost*eta-4*gain).positive(strict=(s != z))
                steps += 1
    print('vectors', len(all_v), 'chains', len(chains), 'mixed', mixed, 'steps', steps)

def width(m):
    b = [1, 2, 4, 8, 12, 18][m] if m < 6 else (28*m)//3-30-(m >= 13)
    r = b-1-m
    return 1 + m*x + r*x**2 + (r//2)*x**2*(x-1)


def link(h):
    return t**3 + h*x + (3*h//2)*x**2


def pieces():
    for m in range(29):
        (goal-width(m)).positive(strict=True)
    # One exterior event. All inequalities below are multiplied by four.
    (2*eta-4*(x*t**2+z*x)).positive(strict=True)
    for m in range(10):
        twice = 18 if m == 0 else 24+3*m
        twice_six = 2+2*(6+m)*x+twice*x**2+4*x**3
        (4*t**4+(6+2*m)*eta-2*t*twice_six-4*z**2).positive(strict=True)
    for q in (1, 2):
        for extra in range(3):
            g = 6 if extra == 2 else 4
            fee = [2*z*x-x**2, 4*z*x-3*x**2, z**2][extra]
            data = []
            for m in (range(2, 25) if q == 1 else range(21)):
                c = 8*(q-1)+2*m+extra
                h = (m+4*(q-1)+g)//4
                cap = width(m+3*q)+q*x*link(h)+fee
                data.append((4*t**4+c*eta-4*cap).positive(strict=True))
            print('ends', q, 'excess', extra, 'minima', *map(min, zip(*data)))
            if not extra:
                print('doubled margins', *(d[0]//2 for d in data))
    print('shifted coefficients', *goal.shift())


def regression():
    """A four-cycle between two layers can restore a pairing of men.

    Both old marks are still needed in the new backward direction.
    In particular no mixed two-unit support reaches the earlier swap.
    """
    events = [(0, 4), (0, 1), (2, 3), (4, 5), (6, 7),
              (0, 2, 1, 3), (0, 1), (2, 3)]
    old = (1, 2, 3, 4)
    new = (6, 7, 3, 4)
    matching = list(range(8))
    seen = [{j} for j in matching]
    past = []
    for i, event in enumerate(events):
        before = matching.copy()
        for a, b in zip(event, event[1:]+event[:1]):
            matching[a] = before[b]
            assert matching[a] not in seen[a]
            seen[a].add(matching[a])
        parents = {j for j in range(i) if set(events[j]) & set(event)}
        past.append(parents.union(*(past[j] for j in parents)))
    cuts = [c for c in combinations(range(8), 4)
            if all(i not in past[j] for i, j in combinations(c, 2))]
    assert cuts == [old, tuple(sorted(new))]
    assert events[old[0]] == events[new[0]]
    direct = [{k for k, i in enumerate(new) if j in past[i]}
              for j in (0, 1, 2, 5)]
    assert direct == [{0, 1, 2}, {0, 1}, {0, 1}, {0, 1}]
    print('repeated pairing', len(cuts), 'cuts, earliest support', len(direct[0]))


if __name__ == '__main__':
    regression()
    transitions(local())
    pieces()
