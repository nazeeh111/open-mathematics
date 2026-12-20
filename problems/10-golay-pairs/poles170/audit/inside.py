"""Independent checks starting at the supplied magnitude lists."""

from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache, cache
from math import prod, gcd
from pathlib import Path
from collections import Counter, defaultdict
from time import monotonic

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")
ROOT = Path(__file__).resolve().parents[1]


@cache
def val(n, p):
    return 1 + val(n // p, p) if n % p == 0 else 0


@cache
def primes(d):
    out = set()
    f = 2
    while f * f <= d:
        while d % f == 0:
            out.add(f)
            d //= f
        f += 1
    return out | ({d} if d > 1 else set())


@cache
def dyck(m):
    result = []
    for starts in combinations(range(m), m // 2):
        stack = []
        pairs = []
        for j in range(m):
            if j in starts:
                stack.append(j)
            elif stack:
                pairs.append((stack.pop(), j, not stack))
            else:
                break
        else:
            if sum(x for a, b, x in pairs) >= 3:
                result.append(pairs)
    return result


def between(n, a, b, swaps):
    row = [0] * n
    mult = 1
    for i in range(a, b):
        if i in swaps:
            mult = -mult
        row[i] = mult
    return tuple(row)


def at2(w):
    n = len(w) - 1
    marks = [j for j, x in enumerate(w) if x.numerator * x.denominator % 2]
    twos = [val(x.denominator, 2) for x in w]
    assert len(marks) == sum(twos) * 2
    forced = {i for i, u in enumerate(twos) if u}
    for pairs in dyck(len(marks)):
        eq = []
        tests = []
        for i, j, _ in pairs:
            a, b = marks[i], marks[j]
            k = (j - i + 1) // 2
            if sum(twos[a : b + 1]) < k:
                break
            if k == 1:
                eq.append(between(n, a, b, forced))
            else:
                tests.append((a, b, 2**k))
        else:
            yield eq, tests


def odd_tests(w, p, stats):
    n = len(w) - 1
    poles = {
        i: val(x.denominator, p) for i, x in enumerate(w) if x.denominator % p == 0
    }
    sig = {
        i: val(x.numerator**2 + x.denominator**2, p)
        for i, x in enumerate(w)
        if (x.numerator**2 + x.denominator**2) % p == 0
    }
    residues = {
        i: x.numerator * pow(x.denominator, p - 2, p) % p
        for i, x in enumerate(w)
        if i not in poles and x.numerator % p
    }
    groups = []
    tests = []

    def section(lo, hi):
        holes = [j for j in poles if lo <= j <= hi]
        r = sum(poles[j] for j in holes)
        assert r
        # Try the rightmost available cut instead.
        for j, m in reversed(list(sig.items())):
            if holes[0] < j < holes[-1] and m >= r:
                stats["cut"] += 1
                section(lo, j)
                section(j, hi)
                return
        ends = [i for i in sig if lo <= i <= hi]
        assert ends[0] < holes[0] and ends[-1] > holes[-1]
        if r > 1:
            tests.append((ends[0], ends[-1], p**r))
        middle = [i for i in ends if holes[0] < i < holes[-1]]
        require = set()
        if len(holes) == 2 and min(poles[j] for j in holes) == 1:
            if len(middle) == 1 and r == 2 and sig[middle[0]] == 1:
                stats["simple exclusion"] += 1
                groups.append([])
                return
            if len(middle) > 1:
                require = {j for j in holes if r - poles[j] == 1}
                stats["required"] += 1
        alts = []
        for a, b in zip(ends, ends[1:]):
            local = [j for j in holes if a < j < b]
            if not local:
                continue
            if len(local) == 1:
                (h,) = local
                left = sorted(i for i in residues if a <= i < h)
                right = sorted((i for i in residues if h < i <= b), reverse=True)
                these = []
                if len(left) == len(right):
                    eq = []
                    links = []
                    for i, j in zip(left, right):
                        m = residues[i] * pow(residues[j], p - 2, p) % p
                        if m not in [1, p - 1]:
                            break
                        eq.append(between(n, i, j, [h]))
                        links.append((i, j, -1 if m == 1 else 1))
                    else:
                        these.append((eq, links))
                if h in require:
                    groups.append(these)
                else:
                    alts += these
            else:
                stats["multi-gap"] += 1
                # Consecutive visible rotations which straddle a pole.
                for i, j in sorted(
                    {
                        (
                            max(u for u in residues if u < h),
                            min(u for u in residues if u > h),
                        )
                        for h in local
                    }
                ):
                    alts.append(([between(n, i, j, local)], []))
        if not require:
            groups.append(alts)

    section(0, n)
    return groups, tests


def placements(k, counts, stats, filterwords=None):
    for index, line in enumerate((ROOT / f"lists{k}.txt").read_text().splitlines()[6:]):
        id_, h, m, *xs = line.split()
        w = tuple(map(F, xs))
        h = int(h)
        assert index == int(id_) and prod(1 + x * x for x in w) * F(2) ** h == 85
        assert sum(bool(primes(t.denominator) - {2}) for t in w) == k
        if h < 2 or sum(x.denominator % 2 == 0 for x in w) < 3:
            continue
        if filterwords is not None and index not in filterwords:
            continue
        ps = sorted(set.union(*(primes(x.denominator) for x in w)) - {2})
        n = len(w) + h
        for ones in combinations(range(1, n - 1), h - 2):
            word = list(w)
            word.insert(0, F(1))
            for i in ones:
                word.insert(i, F(1))
            word = tuple(word) + (F(1),)
            if filterwords is not None and word not in filterwords[index]:
                continue
            counts["placements"] += 1
            at = list(at2(word))
            if not at:
                continue
            counts["at two"] += 1
            choices = []
            constraints = []
            for p in ps:
                gs, ts = odd_tests(word, p, stats)
                choices += gs
                constraints += ts
            if not all(choices):
                continue
            counts["odd primes"] += 1
            for sel in product(*choices):
                for at_eq, at_tests in at:
                    counts["systems"] += 1
                    yield (
                        index,
                        word,
                        at_eq + sum((u for u, v in sel), []),
                        sum((v for u, v in sel), []),
                        at_tests + constraints,
                    )


def primitive(v):
    g = gcd(*v)
    return tuple(x // g for x in v) if g else v


def restrict(matrix, row):
    a = next(i for i, x in enumerate(row) if x)
    raw = tuple(
        tuple(u * row[a] - t[a] * row[j] for j, u in enumerate(t) if j != a)
        for t in matrix
    )
    g = gcd(*(u for t in raw for u in t))
    if g >= 2:
        return tuple(tuple(x // g for x in t) for t in raw)
    return raw


def activerays(n, eq):
    mat = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    for e in eq:
        row = tuple(sum(c * x for c, x in zip(col, e)) for col in zip(*mat))
        if any(row):
            mat = restrict(mat, row)
            if any(not any(t) for t in mat):
                return ()
    # Extreme rays arise from independent active coordinate hyperplanes.
    # Pick d-1 of these from an exact d-dimensional nullspace.
    out = set()

    def rec(matrix, start):
        dim = len(matrix[0])
        if dim == 1:
            v = tuple(t[0] for t in matrix)
            if max(v) <= 0:
                v = tuple(-x for x in v)
            if min(v) >= 0 and max(v) > 0:
                out.add(primitive(v))
            return
        seen = set()
        for i in range(start, n - dim + 2):
            row = primitive(matrix[i])
            if not any(row) or row in seen:
                continue
            seen.add(row)
            seen.add(tuple(-t for t in row))
            rec(restrict(matrix, row), i + 1)

    rec(mat, 0)
    if not out or any(max(col) == 0 for col in zip(*out)):
        return ()
    assert all(
        min(r) >= 0 and all(sum(x * y for x, y in zip(e, r)) == 0 for e in eq)
        for r in out
    )
    return tuple(sorted(out))


def signs(w, links):
    # Enumerate all free signs modulo connected components of the link graph.
    graph = defaultdict(list)
    for i, j, s in links:
        graph[i].append((j, s))
        graph[j].append((i, s))
    groups = []
    color = {}
    for i in range(len(w)):
        if i in color:
            continue
        color[i] = 1
        groups.append([i])
        for j in groups[-1]:
            for t, m in graph[j]:
                if t in color:
                    if color[t] != color[j] * m:
                        return
                else:
                    groups[-1].append(t)
                    color[t] = color[j] * m
    word = [None] * len(w)
    for values in product((1, -1), repeat=len(groups) - 1):
        for g, x in zip(groups, (1,) + values):
            for i in g:
                word[i] = (x * color[i] * w[i].numerator, w[i].denominator)
        yield tuple(word)


def evaluate(w, q):
    # Evaluate a product of Gaussian integers over Z, with no modular reductions.
    x, y = 1, 0
    for t, d in reversed(w):
        x, y = d * x - t * y, t * x + d * y
    return x % q == 0 and y % q == 0


def audit(k, deep, select=None, filterwords=None):
    counts = Counter()
    stats = Counter()
    expected = Counter()
    got = Counter()
    t = monotonic()
    for line in (ROOT / f"cases{k}.txt").read_text().splitlines()[1:]:
        if "|" in line:
            fields = line.split()
            if select and int(fields[0]) not in select:
                continue
            if filterwords is not None and (
                int(fields[0]) not in filterwords
                or tuple(map(F, fields[7:])) not in filterwords[int(fields[0])]
            ):
                continue
            expected[tuple(fields if deep else fields[:4] + fields[7:])] += 1
    for i, w, eq, links, tests in placements(k, counts, stats, filterwords):
        if select and i not in select:
            continue
        rays = activerays(len(w) - 1, eq)
        if not rays:
            continue
        counts["positive cones"] += 1
        den = prod(x.denominator for x in w)
        local = Counter()
        for word in signs(w, links):
            local["signs"] += 1
            if not evaluate(word, den) or any(
                not evaluate(word[a : b + 1], q) for a, b, q in tests
            ):
                continue
            local["at_one"] += 1
            if deep:
                for cone in survive(word, rays, tests):
                    local[terminal(i, word, cone, den)] += 1
        counts.update(local)
        row = [i, len(rays), local["signs"], local["at_one"]]
        if deep:
            row.extend([local["terms"], local["projection"], "|"])
        row = tuple(map(str, row + list(w)))
        got[row] += 1
        if got[row] > expected[row]:
            raise AssertionError((row, [t for t in expected if t[0] == str(i)]))
        if deep and (
            filterwords is not None or k == 4 or counts["positive cones"] % 10 == 0
        ):
            print(k, i, round(monotonic() - t, 3), counts, flush=True)
    print("summary", k, round(monotonic() - t, 3), counts, stats, flush=True)
    assert got == expected, (got - expected, expected - got)


def normalized(w, q):
    out = []
    for x, y in w:
        # Remove arbitrary unit factors from each rotation.
        a = pow(y if gcd(y, q) == 1 else x, -1, q)
        out.append((x * a % q, y * a % q))
    neg = tuple((-x % q, 1) if y == 1 else (1, -y % q) for x, y in out)
    return min(tuple(out), neg)


@lru_cache(maxsize=320)
def paths(w, q):
    # Enumerate row paths from the left. A bit indicates a lower coordinate.
    # Hold exact integer coefficients until the last stage for the global word.
    both = []
    for first in [0, 1]:
        out = []

        def rec(j, mask, row, value):
            x, y = w[j]
            for target, factor in enumerate(((x, y) if row else (y, -x))):
                z = value * factor
                if q:
                    z %= q
                if not z:
                    continue
                if j == len(w) - 1:
                    if not target:
                        out.append((mask, z))
                else:
                    rec(j + 1, mask + (target << j), target, z)

        rec(0, 0, first, 1)
        both.append(tuple(out))
    return tuple(both)


@lru_cache(maxsize=250000)
def delay_sum(row, mask):
    if not mask:
        return 0
    low = mask & -mask
    return row[low.bit_length() - 1] + delay_sum(row, mask - low)


def reduce_paths(w, q, rays, offset=0):
    both = []
    for row in paths(w, q) if q else paths.__wrapped__(w, q):
        grouped = Counter()
        for mask, c in row:
            m = mask << offset
            grouped[tuple(delay_sum(r, m) for r in rays)] += c
        if q:
            grouped = {k: x % q for k, x in grouped.items() if x % q}
        else:
            grouped = {k: x for k, x in grouped.items() if x}
        both.append(grouped)
    return both


@lru_cache(maxsize=30000)
def partner_equations(support):
    # A collision requires at least one positive and one negative difference.
    # Bitmap k denotes a possible partner indexed by k in each row.
    best = None
    for row in support:
        if not row:
            continue
        n = len(row)
        lo = [0] * n
        hi = [0] * n
        for coord in zip(*row):
            byvalue = defaultdict(int)
            for j, a in enumerate(coord):
                byvalue[a] |= 1 << j
            before, after = {}, {}
            seen = 0
            for a, bits in sorted(byvalue.items()):
                before[a] = seen
                seen |= bits
                after[a] = ((1 << n) - 1) ^ seen
            for j, a in enumerate(coord):
                lo[j] |= before[a]
                hi[j] |= after[a]
        for j in range(n):
            eligible = lo[j] & hi[j]
            if not eligible:
                return ()
            if best is None or eligible.bit_count() < best[0]:
                best = (eligible.bit_count(), row, j, eligible)
    count, row, j, eligible = best
    out = set()
    while eligible:
        i = (eligible & -eligible).bit_length() - 1
        eq = primitive(tuple(x - y for x, y in zip(row[i], row[j])))
        out.add(min(eq, tuple(-x for x in eq)))
        eligible ^= 1 << i
    return tuple(sorted(out))


@lru_cache(maxsize=55000)
def section(rays, eq):
    # Only use edges of actual two-dimensional faces. A face of an orthant
    # section is formed by forcing a set of coordinates to be zero.
    masks = [sum((1 << j) for j, x in enumerate(r) if x) for r in rays]
    new = {r for r, t in zip(rays, eq) if t == 0}
    for i, j in combinations(range(len(rays)), 2):
        if eq[i] * eq[j] >= 0:
            continue
        mask = masks[i] | masks[j]
        if sum((m | mask) == mask for m in masks) > 2:
            continue
        new.add(
            primitive(
                tuple(abs(eq[j]) * x + abs(eq[i]) * y for x, y in zip(rays[i], rays[j]))
            )
        )
    assert new
    return tuple(sorted(new))


@lru_cache(maxsize=45000)
def local_constraints(rays, start, w, q):
    a, b = reduce_paths(w, q, rays, start)
    if not a and not b:
        return frozenset([rays])
    branches = partner_equations((tuple(sorted(a)), tuple(sorted(b))))
    successes = set()
    for eq in branches:
        child = section(rays, eq)
        assert child != rays
        assert all(any(col) for col in zip(*child))
        successes.update(local_constraints(child, start, w, q))
    return frozenset(successes)


def survive(word, rays, tests):
    success = {rays}
    for i, j, q in sorted(tests, key=lambda t: (t[1] - t[0], t[2])):
        w = normalized(word[i : j + 1], q)
        success = {s for r in success for s in local_constraints(r, i, w, q)}
        if not success:
            break
    return success


terminal_words = Counter()
supports = set()
term_stats = Counter()


def terminal(index, word, rays, den):
    a, b = reduce_paths(word, 0, rays)
    total = len(a) + len(b)
    coeffs = [abs(c) for row in (a, b) for c in row.values()]
    assert sum(x * x for x in coeffs) == 85 * den * den
    if total + coeffs.count(den) < 170:
        term_stats[(total, coeffs.count(den))] += 1
        return "terms"
    assert set(coeffs) == {den} and total == 85
    supports.add((tuple(sorted(a)), tuple(sorted(b))))
    terminal_words[index, rays] += 1
    check_factor(index, word, rays)
    return "projection"


X = (0, 1, 3, 6, 7, 10, 12, 13)
Y = (0, 1, 4, 5, 6, 8, 9, 12, 13)


def factor_support(word, gaps, expected):
    # Dense exact arithmetic using actual one-variable delays.
    a = [F(1)]
    b = [F(0)]
    for (u, d), t in zip(word[::-1], (0,) + gaps[::-1]):
        z = F(u, d)
        a = a + [F(0)] * t
        b = [F(0)] * t + b
        a, b = [x - z * y for x, y in zip(a, b)], [z * x + y for x, y in zip(a, b)]
    assert all(x in (-1, 0, 1) for x in a + b)
    assert sum(abs(x) for x in a + b) == expected
    return {tuple(i for i, t in enumerate(row) if t) for row in (a, b)}


def check_factor(index, w, rays):
    assert index in (762, 850)
    if index == 762:
        w = w[::-1]
        rays = tuple(t[::-1] for t in rays)
    assert len(rays) == 3
    unit = {tuple(int(i == j) for j in range(3)) for i in range(3)}
    assert unit <= set(zip(*rays))
    right = (3, 2, 1, 1, 1, 1, 1, 3) if index == 850 else (3, 1, 1, 1, 1, 1, 2, 3)
    assert set(rays) == {(1, 1) + (0,) * 9, (0, 0, 1) + (0,) * 8, (0, 0, 0) + right}
    assert factor_support(w[:3], (1, 1), 5) == {(0, 1, 2), (0, 2)}
    support = factor_support(w[3:], right, 17)
    assert X in support and (Y in support or tuple(13 - i for i in Y[::-1]) in support)


def projection():
    assert len(supports) == 16
    tested = 0
    for upper, lower in supports:
        for q, r, t in product(range(17), repeat=3):
            a = [0] * 17
            b = [0] * 17
            for i, j, k in upper:
                a[(i * q + j * r + k * t) % 17] += 1
            for i, j, k in lower:
                b[(i * q + j * r + k * t) % 17] += 1
            for s in range(17):
                tested += 1
                for j in range(9):
                    if a[j] + a[16 - j] + b[(j - s) % 17] + b[(16 - j - s) % 17] != 10:
                        break
                else:
                    raise AssertionError((q, r, t, s))
    print("projection", tested, flush=True)


def moments():
    powers = (2, 4, 6, 8)
    table = lambda X: {
        p: [sum(pow(2 * z - 13 + t, p, 17) for z in X) % 17 for t in range(17)]
        for p in powers
    }
    u = table(X)
    v = table(Y)
    count = Counter()
    for a, x, y, e in product(range(9), range(17), range(17), range(17)):
        for p in powers:
            z = u[p][(x + e) % 17] + v[p][(y - e) % 17]
            for b in (a + e, a - e, -a + e, -a - e):
                z += u[p][(x + b) % 17] + v[p][(y + b) % 17]
            if p == 2:
                assert (
                    z - (6 * x * x + 11 * y * y + 7 * y + 15 + (2 - x - y) * e)
                ) % 17 == 0
            if z % 17:
                break
            count[p] += 1
    print("moments", count, flush=True)
    assert [count[p] for p in powers] == [2448, 144, 7, 0]


if __name__ == "__main__":
    moments()
    for k in (4, 5):
        audit(k, True)
        print("terminal", terminal_words, len(supports), term_stats, flush=True)
        print(
            "cache",
            local_constraints.cache_info(),
            partner_equations.cache_info(),
            section.cache_info(),
            flush=True,
        )
    projection()
