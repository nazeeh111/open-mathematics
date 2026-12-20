"""Place the ordinary nonzero rotations and obtain necessary delay equations."""
from functools import cache
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

from magnitudes import data, odd, primes
from arithmetic import norm_part

ROOT = Path(__file__).resolve().parent


def read(k):
    seen = set()
    for index, line in enumerate((ROOT / f"lists{k}.txt").read_text().splitlines()[6:]):
        i, h, m, *nums = line.split()
        word = tuple(map(Fraction, nums))
        assert int(i) == index and (int(h), int(m)) == data(word)
        assert word not in seen and word[::-1] not in seen
        assert sum(odd(x.denominator) != 1 for x in word) == k
        seen.add(word)
        yield index, int(h), word
    assert len(seen) == {4: 72, 5: 984}[k]


def valuation(a, p):
    assert a > 0
    count = 0
    while a % p == 0:
        count += 1
        a //= p
    return count


def split(w, p):
    singular, poles, values = [], [], []
    for j, t in enumerate(w):
        a, b = t.numerator, t.denominator
        if b % p == 0:
            poles.append(j)
            values.append(0)
        else:
            k = a*pow(b, -1, p) % p
            values.append(k)
            if (1+k*k) % p == 0:
                singular.append(j)
    return singular, poles, values


def alternating(n, a, b, poles):
    """Sum the delays on [a,b), changing sign on passing any listed pole."""
    return tuple(0 if j < a or j >= b else (-1)**sum(j >= x for x in poles)
                 for j in range(n))


def matchings(w):
    """Return divisibility intervals and the innermost equations at two."""
    singular, poles, _ = split(w, 2)
    n = len(w)-1
    v = tuple(valuation(x.denominator, 2) for x in w)
    assert len(singular) == 2*sum(v)
    if len(poles) < 3:
        return

    @cache
    def pair(lo, hi):
        if lo == hi:
            return [((), ())]
        out = []
        a = singular[lo]
        for j in range(lo+1, hi, 2):
            b = singular[j]
            size = (j+1-lo)//2
            if sum(v[a:b+1]) < size:
                continue
            eq = (alternating(n, a, b, poles),) if size == 1 else ()
            # Signs before the left endpoint may flip the whole equation.
            for (rows, nested), (more, later) in product(pair(lo+1, j), pair(j+1, hi)):
                out.append((rows+more+eq, ((a, b, size),)+nested+later))
        return out

    for rows, intervals in pair(0, len(singular)):
        last = -1
        groups = 0
        for a, b, size in intervals:
            if a > last:
                last = b
                groups += 1
        if groups >= 3:
            yield rows, intervals


def sections(w, p):
    """Cut at a singularity sufficiently divisible to split the two sides."""
    sig, poles, _ = split(w, p)

    def visit(start, end, inside):
        total = sum(valuation(w[j].denominator, p) for j in inside)
        for j in sig:
            if inside[0] < j < inside[-1] and valuation(norm_part(w[j]), p) >= total:
                yield from visit(start, j, [i for i in inside if i < j])
                yield from visit(j, end, [i for i in inside if i > j])
                return
        s = [j for j in sig if start <= j <= end]
        assert s[0] < inside[0] <= inside[-1] < s[-1]
        yield s, inside, total

    yield from visit(0, len(w)-1, poles)


def alternatives(w, p):
    """Each returned group must supply at least one of its alternatives."""
    sig, _, v = split(w, p)
    n = len(w)-1

    def mirror(c):
        a = max(i for i in sig if i < c)
        b = min(i for i in sig if i > c)
        left = [i for i in range(c-1, a-1, -1) if v[i]]
        right = [i for i in range(c+1, b+1) if v[i]]
        if len(left) != len(right):
            return []
        if any((v[i]**2-v[j]**2) % p for i, j in zip(left, right)):
            return []
        eq = tuple(alternating(n, i, j, [c]) for i, j in zip(left, right))
        signs = tuple((i, j, 1 if (v[i]+v[j]) % p == 0 else -1)
                      for i, j in zip(left, right))
        return [(eq, signs)]

    def gap(a, b, holes):
        if not holes:
            return []
        if len(holes) == 1:
            return mirror(holes[0])
        active = [i for i in range(a, b+1) if v[i]]
        return [((alternating(n, i, j, holes),), ())
                for i, j in zip(active, active[1:]) if any(i < h < j for h in holes)]

    for s, poles, total in sections(w, p):
        if len(poles) == 1:
            yield mirror(poles[0])
            continue
        interior = [j for j in s if poles[0] < j < poles[-1]]
        if len(poles) == 2 and interior:
            orders = [valuation(w[j].denominator, p) for j in poles]
            if len(interior) == 1:
                if orders == [1, 1] and valuation(norm_part(w[interior[0]]), p) == 1:
                    yield []
                    return
            elif min(orders) == 1:
                for j, e in zip(poles, orders):
                    if e == max(orders):
                        yield mirror(j)
                continue
        yield [option for a, b in zip(s, s[1:])
               for option in gap(a, b, [j for j in poles if a < j < b])]


def configurations(k, counts):
    for i, h, word in read(k):
        # Work up to transposition and negation of all parameters.
        if sum(t.denominator % 2 == 0 for t in word) < 3 or h < 2:
            continue
        ps = sorted({p for t in word for p in primes(odd(t.denominator))})
        for pos in combinations(range(1, len(word)+h-1), len(word)):
            it = iter(word)
            w = tuple(next(it) if j in pos else Fraction(1) for j in range(len(word)+h))
            counts['placements'] += 1
            divs = list(matchings(w))
            if not divs:
                continue
            counts['at two'] += 1
            choices = [group for p in ps for group in alternatives(w, p)]
            if not all(choices):
                continue
            counts['odd primes'] += 1
            for selection in product(*choices):
                eq = sum((c[0] for c in selection), ())
                sign = sum((c[1] for c in selection), ())
                for rows, intervals in divs:
                    counts['systems'] += 1
                    yield i, w, intervals, sign, rows+eq


def requirements(w, intervals):
    """Subproducts to test, with inclusive endpoints."""
    out = [(a, b, 2**k) for a, b, k in intervals if k >= 2]
    for p in sorted({p for t in w for p in primes(odd(t.denominator))}):
        for s, _, total in sections(w, p):
            if total >= 2:
                out.append((s[0], s[-1], p**total))
    return tuple(sorted(out, key=lambda t: t[1]-t[0]))
