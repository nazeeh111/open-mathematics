"""The 72 lists, odd-prime connections, and simultaneous single-pole reflections."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "poles170"))
from positions import read, sections, valuation, split, alternating
from arithmetic import norm_part, odd, primes
from delays import column, packing, signed, initial


def choices(w):
    """Alternatives before inserting copies of H. A tuple of poles indicates a shared gap."""
    ps = sorted({p for t in w for p in primes(odd(t.denominator))})
    options = []
    for p in ps:
        for s, poles, total in sections(w, p):
            _, _, v = split(w, p)

            def gap(a, b):
                ls = [j for j in poles if a < j < b]
                if not ls:
                    return []
                if len(ls) > 1:
                    return [(p, a, tuple(ls), b)]
                j = ls[0]
                L = [k for k in range(j - 1, a - 1, -1) if v[k] not in (0, 1, p - 1)]
                R = [k for k in range(j + 1, b + 1) if v[k] not in (0, 1, p - 1)]
                if len(L) != len(R) or any(
                    (v[i] ** 2 - v[k] ** 2) % p for i, k in zip(L, R)
                ):
                    return []
                return [(p, a, j, b)]

            sel = [gap(a, b) for a, b in zip(s, s[1:])]
            interior = [j for j in s if poles[0] < j < poles[-1]]
            if len(poles) == 2 and interior:
                orders = [valuation(w[j].denominator, p) for j in poles]
                if len(interior) == 1:
                    if (
                        orders == [1, 1]
                        and valuation(norm_part(w[interior[0]]), p) == 1
                    ):
                        return
                elif min(orders) == 1:
                    for j, e in zip(poles, orders):
                        if e == max(orders):
                            options.append(
                                gap(
                                    max(i for i in s if i < j),
                                    min(i for i in s if i > j),
                                )
                            )
                    continue
            options.append(sum(sel, []))
    yield from product(*options)


def allwords(k):
    for i, h, w in read(k):
        for cond in choices(w):
            yield i, h, w, cond


def constraints(w, c):
    """Count ordinary rotations between mirrored nonzero residues other than ±1."""
    lines = []
    for p, a, j, b in c:
        assert type(j) == int
        _, _, v = split(w, p)
        ls = [i for i in range(a, j) if v[i] not in (0, 1, p - 1)] + [j]
        rs = [i for i in range(b, j, -1) if v[i] not in (0, 1, p - 1)] + [j]
        assert len(ls) == len(rs)
        for x, y, X, Y in zip(ls, rs, ls[1:], rs[1:]):
            left = tuple(range(x, X))
            right = tuple(range(Y, y))
            base = sum(bool(v[i]) for i in left) - sum(
                bool(v[i]) for i in range(Y + 1, y + 1)
            )
            lines.append((left, right, -base))
    return lines


def assignments(h, w, c):
    lines = constraints(w, c)
    # Each mirrored pair of single gaps costs a factor at most 3/4 in path count.
    cap = 1 << (h + len(w))
    upper = {}
    for p, a, j, b in c:
        _, _, v = split(w, p)
        zl = sum(not v[k] for k in range(a, j))
        zr = sum(not v[k] for k in range(j + 1, b + 1))
        bound = 0
        while cap * 3 ** (bound + 1) >= 85 * 4 ** (bound + 1):
            bound += 1
        for x, y, z in ((a, j, zl), (j, b, zr)):
            for k in range(x, y):
                limit = bound + zl + zr - (y - x - z)
                upper[k] = min(upper.get(k, limit), limit)
    d = [0 if k not in upper else None for k in range(len(w) - 1)]

    def visit():
        nums = []
        for l, r, b in lines:
            v = b - sum(d[t] or 0 for t in l) + sum(d[t] or 0 for t in r)
            ls = [x for x in l if d[x] is None]
            rs = [x for x in r if d[x] is None]
            if not ls and not rs:
                if v:
                    return
                continue
            if v > sum(upper[x] for x in ls) or -v > sum(upper[x] for x in rs):
                return
            if len(ls) + len(rs) == 1:
                k = (ls + rs)[0]
                val = v if ls else -v
                if not 0 <= val <= upper[k]:
                    return
                d[k] = val
                yield from visit()
                d[k] = None
                return
            nums.append((len(ls) + len(rs), (ls + rs)[0]))
        if not nums:
            assert None not in d
            yield tuple(d)
            return
        k = min(nums)[1]
        for v in range(upper[k] + 1):
            d[k] = v
            yield from visit()
        d[k] = None

    yield from visit()


def expand(w, c, d):
    """Insert d H rotations, match nonzero residues and combine overlapping intervals."""
    g = []
    pos = []
    for k, x in enumerate(w):
        if k:
            g.extend([F(1)] * d[k - 1])
        pos.append(len(g))
        g.append(x)
    n = len(g) - 1
    links = []
    eq = []
    spans = []
    parent = list(range(n))

    def root(k):
        while k != parent[k]:
            k = parent[k]
        return k

    for p, a, j, b in sorted(c, key=lambda c: c[1]):
        a, j, b = (pos[k] for k in (a, j, b))
        if not spans or spans[-1][1] < a:
            spans.append([a, b])
        else:
            spans[-1][1] = max(spans[-1][1], b)
        _, _, v = split(g, p)
        l = [k for k in range(j - 1, a - 1, -1) if v[k]]
        r = [k for k in range(j + 1, b + 1) if v[k]]
        assert len(l) == len(r)
        x = y = j
        for i, k in zip(l, r):
            assert not (v[i] ** 2 - v[k] ** 2) % p
            links.append((i, k, 1 if (v[i] + v[k]) % p == 0 else -1))
            if x == i + 1 and k == y + 1:
                parent[root(i)] = root(y)
            eq.append(alternating(n, i, k, [j]))
            x, y = i, k
    freq = Counter(root(i) for i in range(n))
    return tuple(g), pos, links, eq, spans, prod(v + 1 for v in freq.values())


def trials(k=4):
    for i, h, w, c in allwords(k):
        if any(type(j) != int for p, a, j, b in c):
            continue
        for d in assignments(h, w, c):
            g, pos, links, eq, spans, m = expand(w, c, d)
            weight = F(85) * F(2) ** (sum(d) - h)
            if 2 * m < weight:
                continue
            rays = initial(len(g) - 1, eq)
            if not rays:
                continue
            yield i, h, w, c, d, g, pos, links, eq, spans, weight, rays


def histogram(word, spans, gaps):
    ends = {l: r for l, r in spans}
    counts = Counter({1: 1})
    j = 0
    while j < len(word):
        k = ends.get(j, j)
        a, b = column(word[j : k + 1], gaps[j:k])
        sub = Counter(abs(x) for row in (a, b) for x in row.values())
        merged = Counter()
        for l, m in counts.items():
            for x, y in sub.items():
                merged[l * x] += m * y
        counts = merged
        j = k + 1
    return counts


def bound(word, spans, gaps, wt, mults=(1, 3, 5, 7, 15, 33, 77, 161)):
    """Singleton and odd-multiplier tests on a multiset of path coefficients."""
    den = prod(y for x, y in word)
    counts = histogram(word, spans, gaps)
    n = sum(counts.values())
    if n + counts[den] < 2 * wt:
        return False
    for u in mults:
        if (
            sum(abs((u * x + den) % (2 * den) - den) * m for x, m in counts.items())
            < wt * den
        ):
            return False
    return True


def basis(rays):
    """Prefix parities. Changing signs in this span preserves all formal magnitudes."""
    piv = {}
    for r in rays:
        x = 0
        b = 0
        for i, v in enumerate(r):
            b ^= v & 1
            x |= b << (i + 1)
        while x:
            k = x.bit_length() - 1
            if k not in piv:
                piv[k] = x
                break
            x ^= piv[k]
    return sorted(piv.values(), reverse=True)


def residue(word, piv):
    s = sum(int(x < 0) << k for k, (x, y) in enumerate(word))
    for v in piv:
        s = min(s, s ^ v)
    return s


def surviving():
    for i, h, w, c, d, g, pos, links, eq, spans, weight, rays in trials():
        piv = basis(rays)
        seen = {}
        gaps = packing(rays)[2]
        total = ok = 0
        for word in signed(g, links):
            t = residue(word, piv)
            if t not in seen:
                seen[t] = bound(word, spans, gaps, weight)
            total += 1
            ok += int(seen[t])
        print("single", i, tuple(d), len(g), len(rays), weight, total, len(seen), ok)
        if ok:
            yield i, d, g, links, eq, spans


def simple():
    """Apply the additional valuation and reflection tests in the paper."""
    for i, d, g, links, eq, spans in surviving():
        w = g
        # The indices below are zero based, as in lists4.txt. Check the exact
        # position and the two adjacent norm valuations at the double pole.
        if i in (6, 7, 30, 31, 52, 59, 60, 61, 63, 65, 66):
            w = tuple(x for x in g if x != 1)
            (j,) = [j for j, x in enumerate(w) if x.denominator % 25 == 0]
            a, b = (valuation(norm_part(w[j + k]), 5) for k in (-1, 1))
            if i == 6:
                assert a == b == 1
            elif i in (31, 61, 66):
                assert min(a, b) >= 2
            else:
                assert min(a, b) == 1 and max(a, b) > 1
        if i in (7, 30, 52, 59, 60, 63, 65):
            continue
        if i == 6:
            assert not sum(d)
            p = 5
            _, _, v = split(w, p)
            assert (v[2] ** 2 - v[6] ** 2) % 5 == 0
            links.append((2, 6, 1 if (v[2] + v[6]) % p == 0 else -1))
            eq.append((0, 0, 1, 0, 0, -1))
            spans = [[0, 6]]
        if i in (61, 66):
            assert not sum(d)
            q = 1 if i == 61 else 0
            p = 5
            _, _, v = split(w, p)
            assert (v[q] ** 2 - v[q + 2] ** 2) % 5 == 0
            links.append((q, q + 2, 1 if (v[q] + v[q + 2]) % p == 0 else -1))
            eq.append(alternating(len(w) - 1, q, q + 2, [q + 1]))
            spans = [[q, q + 5]]
        free = tuple(
            k for k in range(len(g) - 1) if not any(a <= k < b for a, b in spans)
        )
        yield i, d, g, links, eq, free
