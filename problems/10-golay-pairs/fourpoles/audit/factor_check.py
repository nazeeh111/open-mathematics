"""Independent audit of Sections 5 and 6 of fourpoles.tex.

Run python3 -B audit/factor_check.py from fourpoles. Only the 30+9
input families come from the original enumerator. Construct the matchings
using balanced parentheses, eliminate gap variables directly over Q, and test
strict positivity by Fourier-Motzkin elimination. Multiply from left to right
by reflecting exponents in the current span. Check all signs independently.
Compare the reconstructed counts per input and factor with records.txt.
No external libraries, file writes, or subprocesses.
"""

from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction
from functools import cache, lru_cache
from io import StringIO
from itertools import combinations, product
from math import gcd, prod
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run this audit with Python assertions enabled")

ROOT = Path(__file__).resolve().parents[1]


def source():
    sys.path.insert(0, str(ROOT))
    from mirrors import simple
    from paired import paired

    with redirect_stdout(StringIO()):
        return list(simple()), list(paired())


def primitive(row):
    g = gcd(*row)
    return tuple(x // g for x in row) if g > 1 else row


def feasible(forms):
    """Does some rational vector make all the indicated linear forms > 0?"""
    rows = {primitive(r) for r in forms}
    while rows:
        if any(not any(r) for r in rows):
            return False

        def cost(i):
            return sum(r[i] > 0 for r in rows) * sum(r[i] < 0 for r in rows)

        j = min(range(len(next(iter(rows)))), key=cost)
        lower, upper, keep = [], [], set()
        for r in rows:
            tail = r[:j] + r[j + 1 :]
            if r[j] == 0:
                keep.add(tail)
            elif r[j] > 0:
                lower.append((r[j], tail))
            else:
                upper.append((-r[j], tail))
        for (p, x), (q, y) in product(lower, upper):
            keep.add(primitive(tuple(q * a + p * b for a, b in zip(x, y))))
        rows = keep
    return True


@lru_cache(maxsize=50000)
def impose(forms, diff):
    """Each gap is one row of forms applied to free variables.
    Set diff = 0 by solving it for its leftmost nonzero variable.
    Clear all denominators by a common factor. Free variables stay
    positive because each one is still a scaled original gap.
    """
    if not any(diff):
        return forms
    if min(diff) >= 0 or max(diff) <= 0:
        return ()
    j = next(i for i, x in enumerate(diff) if x)
    p = abs(diff[j])
    sign = 1 if diff[j] > 0 else -1
    out = tuple(
        tuple(
            p * x - sign * r[j] * y for i, (x, y) in enumerate(zip(r, diff)) if i != j
        )
        for r in forms
    )
    d = gcd(*(gcd(*r) for r in out))
    if d > 1:
        out = tuple(tuple(x // d for x in r) for r in out)
    return out if feasible(out) else ()


@lru_cache(maxsize=4000)
def parameterize(n, rows):
    forms = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    for row in rows:
        assert len(row) == n
        diff = tuple(sum(x * y for x, y in zip(row, col)) for col in zip(*forms))
        forms = impose(forms, primitive(diff))
        if not forms:
            break
    return forms


def signed_words(mags, links):
    """One binary sign for each connected component of the sign graph."""
    edges = [[] for _ in mags]
    for i, j, ratio in links:
        assert 0 <= i < j < len(mags) and ratio in (-1, 1)
        edges[i].append((j, ratio))
        edges[j].append((i, ratio))
    comp, sign = [-1] * len(mags), [1] * len(mags)
    groups = 0
    for i in range(len(mags)):
        if comp[i] >= 0:
            continue
        stack = [i]
        comp[i] = groups
        while stack:
            j = stack.pop()
            for k, ratio in edges[j]:
                if comp[k] < 0:
                    comp[k] = groups
                    sign[k] = sign[j] * ratio
                    stack.append(k)
                elif sign[k] != sign[j] * ratio:
                    return
        groups += 1
    for bits in product((1, -1), repeat=groups - 1):
        s = (1,) + bits
        yield tuple(
            (s[comp[i]] * sign[i] * t.numerator, t.denominator)
            for i, t in enumerate(mags)
        )


@lru_cache(maxsize=100000)
def reflect(span, point):
    return tuple(x - y for x, y in zip(span, point))


def column(word, gaps):
    """F -> F D^l R. Use the reversed perpendicular to recover column two."""
    assert len(gaps) == len(word) - 1
    span = (0,) * (len(gaps[0]) if gaps else 0)
    u, d = word[0]
    a, b = {span: d}, {span: u}
    for (u, d), gap in zip(word[1:], gaps):
        span = tuple(x + y for x, y in zip(span, gap))
        c = {x: d * t for x, t in a.items()}
        e = {x: d * t for x, t in b.items()}
        for x, t in b.items():
            y = reflect(span, x)
            c[y] = c.get(y, 0) - u * t
        for x, t in a.items():
            y = reflect(span, x)
            e[y] = e.get(y, 0) + u * t
        a, b = ({x: t for x, t in row.items() if t} for row in (c, e))
    return a, b


def denominator(word):
    return prod(d for u, d in word)


def cuts(specs):
    checks = Counter()
    for i, _, g, links, eq, free in specs:
        if not free:
            continue
        forms = parameterize(len(g) - 1, tuple(eq))
        assert forms
        for word in signed_words(g, links):
            for l, r in zip((0,) + tuple(k + 1 for k in free), free + (len(g) - 1,)):
                sub = word[l : r + 1]
                d = denominator(sub)
                odd = d // (d & -d)
                if odd == 1:
                    continue
                divisible = all(
                    t % odd == 0
                    for row in column(sub, forms[l:r])
                    for t in row.values()
                )
                checks[i, divisible] += 1
                if i in (40, 58):
                    check_shared_cut(word, forms, l, r)
                else:
                    assert divisible, (i, word, l, r)
    return checks


def v2(d):
    return (d & -d).bit_length() - 1


def segments(specs):
    seen = set()
    for i, d, g, links, eq, free in specs:
        bounds = (0,) + tuple(k + 1 for k in free) + (len(g),)
        assert tuple(sorted(set(bounds))) == bounds
        for l, r in zip(bounds, bounds[1:]):
            assert g[l] != 1 and g[r - 1] != 1
            for a, b, _ in links:
                assert (l <= a < r) == (l <= b < r)
            for row in eq:
                assert not any(row[k] for k in free)
                if any(row[l : r - 1]):
                    assert not any(row[:l] + row[r - 1 :])
        for l, stop in combinations(bounds, 2):
            r = stop - 1
            key = (
                g[l:stop],
                tuple((a - l, b - l, s) for a, b, s in links if l <= a <= r),
                tuple(row[l:r] for row in eq if any(row[l:r])),
                tuple(k - l for k in free if l <= k < r),
            )
            if key not in seen:
                seen.add(key)
                yield (i, "".join(map(str, d)), l, r), key


def placements(g, links, eq, free):
    b = sum(v2(t.denominator) for t in g)
    m = len(free) + 2
    for counts in product(range(2 * b + 1), repeat=m):
        if counts[0] == 0 or counts[-1] == 0 or sum(counts) > 2 * b:
            continue
        added = dict(zip((-1,) + free + (len(g) - 1,), counts))
        w, pos = [Fraction(1)] * counts[0], []
        for i, t in enumerate(g):
            pos.append(len(w))
            w.append(t)
            w.extend([Fraction(1)] * added.get(i, 0))
        weight = prod(1 + t * t for t in w)
        if weight.denominator != 1:
            continue
        n = len(w) - 1
        pairs = tuple((pos[x], pos[y], s) for x, y, s in links)
        internal = {pos[i]: i for i in range(len(g) - 1) if i not in free}
        needed = set(range(n)).difference(internal)
        rows = tuple(
            tuple(row[internal[j]] if j in internal else 0 for j in range(n))
            for row in eq
        )
        yield tuple(w), pairs, rows, needed, int(weight), b


@cache
def parentheses(b):
    """All balanced strings with b pairs, expressed as pairs of indices."""
    out = []
    for opens in combinations(range(2 * b), b):
        stack, arcs = [], []
        for j in range(2 * b):
            if j in opens:
                stack.append(j)
            elif stack:
                i = stack.pop()
                arcs.append((i, j, not stack))
            else:
                break
        else:
            out.append(tuple(arcs))
    return out


def matchings(w, needed, wt, b):
    marks = [i for i, t in enumerate(w) if t.numerator * t.denominator % 2]
    mass = [v2(t.denominator) for t in w]
    where = {a: j for j, a in enumerate(marks)}
    n = len(w) - 1
    # An unmatched mark cannot be incident with a required delay.
    may_skip = [i for i in marks if i - 1 not in needed and i not in needed]
    left_over = len(marks) - 2 * b
    if left_over < 0:
        return
    for skips in combinations(may_skip, left_over):
        kept = [i for i in marks if i not in skips]
        for pattern in parentheses(b):
            covered, arcs, rows = set(), [], []
            for x, y, outer in pattern:
                a, z = kept[x], kept[y]
                if where[z] - where[a] != y - x:
                    break
                k = (y - x + 1) // 2
                v = sum(mass[a : z + 1])
                if v < k or (outer and v != k):
                    break
                if a == 0 and z == n and wt not in (1, 5):
                    break
                if outer:
                    covered.update(range(a, z))
                if k == 1:
                    s, row = 1, [0] * n
                    for j in range(a, z):
                        if mass[j]:
                            s = -s
                        row[j] = s
                    rows.append(tuple(row))
                arcs.append((a, z, k))
            else:
                if needed.issubset(covered):
                    yield tuple(rows), tuple(sorted(arcs))


def factors(specs):
    for label, segment in segments(specs):
        for w, pairs, rows, needed, wt, b in placements(*segment):
            for extra, arcs in matchings(w, needed, wt, b):
                forms = parameterize(len(w) - 1, rows + extra)
                if forms:
                    yield label, w, pairs, rows + extra, forms, wt, arcs


def check_shared_cut(word, forms, l, r):
    """At 40 and 58 the pieces may need a further delay specialization.

    Split at x = ±9/13. If A and B are the cleared sides including x,
    then A[:,0] B[0,:] equals 13 times the cleared long piece mod 125
    since 13^2 + 9^2 = 250. Check the two factors directly. After
    division by 25 the product over F5 is a column with nonzero top
    constant times q(z) (1,t). Positive separating delays prevent any
    exterior nonpole word from annihilating either vector. Thus q(z)
    must vanish at a specialization making the full product integral.
    """
    m = l + 2
    assert abs(word[m][0]) == 9 and word[m][1] == 13
    assert (
        denominator(word[l : r + 1]) // (1 << v2(denominator(word[l : r + 1])))
        == 13 * 125
    )
    whole = column(word[l : r + 1], forms[l:r])
    assert all(t % (13 * 25) == 0 for row in whole for t in row.values())
    A = column(word[l : m + 1], forms[l:m])
    assert all(t % 5 == 0 for row in A for t in row.values())
    assert A[0][(0,) * len(forms[0])] % 25 != 0
    c, e = column(word[m : r + 1], forms[m:r])
    span = tuple(map(sum, zip(*forms[m:r])))
    f = {reflect(span, x): -t for x, t in e.items()}
    assert all(t % 5 == 0 for row in (c, f) for t in row.values())
    assert any(
        all((f.get(x, 0) - s * c.get(x, 0)) % 25 == 0 for x in c.keys() | f.keys())
        for s in range(5)
    )


def at_one(word, divisor):
    real, imag = 1, 0
    for u, d in word:
        real, imag = real * d - imag * u, real * u + imag * d
    return real % divisor == imag % divisor == 0


def score(rows, den, wt):
    counts = Counter(abs(c) for row in rows for c in row.values())
    assert sum(c * c * n for c, n in counts.items()) == wt * den * den
    if sum(counts.values()) + counts[den] < 2 * wt:
        return False
    for u in (1, 3, 5, 7, 15, 33, 77, 161):
        residues = ((u * c % (2 * den), m) for c, m in counts.items())
        if sum(min(r, 2 * den - r) * m for r, m in residues) < wt * den:
            return False
    return True


@lru_cache(maxsize=40000)
def merge(forms, x, y):
    diff = tuple(a - b for a, b in zip(x, y))
    return impose(forms, primitive(diff))


def partners(forms, rows, wrong):
    """Choose an offending exponent near a boundary of its support.
    Try every coordinate-wise incomparable partner. Each imposes one
    linear equality on free variables. Check positivity independently.
    """
    # Check up to two extremal terms in each bad row for fewest children.
    best = None
    for row, bad in zip(rows, wrong):
        if bad:
            for x in {min(bad, key=sum), max(bad, key=sum)}:
                children = set()
                for y in row:
                    if x == y:
                        continue
                    if not (
                        any(a < b for a, b in zip(x, y))
                        and any(a > b for a, b in zip(x, y))
                    ):
                        continue
                    c = merge(forms, x, y)
                    if c:
                        assert len(c[0]) + 1 == len(forms[0])
                        children.add(c)
                    if best is not None and len(children) >= len(best):
                        break
                else:
                    if not children:
                        return set()
                    if best is None or len(children) < len(best):
                        best = children
    assert best is not None
    return best


@lru_cache(maxsize=10000)
def divisible(forms, start, word, divisor):
    rows = column(word, forms[start : start + len(word) - 1])
    active = tuple(tuple(x for x, t in row.items() if t % divisor) for row in rows)
    if not any(active):
        return frozenset([forms])
    return frozenset(
        solution
        for c in partners(forms, active, active)
        for solution in divisible(c, start, word, divisor)
    )


def residual(forms, word, tests):
    states = {forms}
    for l, r, q in tests:
        sub = tuple((u % q, d % q) for u, d in word[l : r + 1])
        states = {child for f in states for child in divisible(f, l, sub, q)}
        if not states:
            break
    return states


def ternary(forms, word, den, wt):
    todo, done, accepted = [forms], set(), set()
    while todo:
        state = todo.pop()
        if state in done:
            continue
        done.add(state)
        rows = column(word, state)
        if not score(rows, den, wt):
            continue
        wrong = tuple(tuple(x for x, t in row.items() if abs(t) != den) for row in rows)
        if not any(wrong):
            accepted.add(state)
        else:
            todo.extend(partners(state, rows, wrong) - done)
    return accepted


def summarize(specs, verbose=False):
    factors_seen = Counter()
    counts, weights = Counter(), Counter()
    for j, (label, w, pairs, eq, forms, wt, arcs) in enumerate(factors(specs)):
        tests = sorted(
            ((l, r, 2**k) for l, r, k in arcs if k > 1),
            key=lambda t: (t[1] - t[0], t[0]),
        )
        c = Counter()
        for word in signed_words(w, pairs):
            c["signs"] += 1
            den = denominator(word)
            if not at_one(word, den) or not all(
                at_one(word[l : r + 1], q) for l, r, q in tests
            ):
                continue
            c["eval"] += 1
            if not score(column(word, forms), den, wt):
                continue
            c["score"] += 1
            for state in residual(forms, word, tests):
                c["resid"] += 1
                accepted = ternary(state, word, den, wt)
                if accepted:
                    c["survives"] += len(accepted)
                    weights[wt] += len(accepted)
        row = (
            *label,
            wt,
            *(c[k] for k in ("signs", "eval", "score", "resid", "survives")),
        )
        factors_seen[row] += 1
        counts.update(c)
        if verbose:
            print("factor", j, *row, flush=True)
    print(
        "summary",
        sum(factors_seen.values()),
        sorted(counts.items()),
        sorted(weights.items()),
        flush=True,
    )
    assert set(weights).issubset({5, 10})
    return factors_seen


def reference():
    expected = {}
    for line in (ROOT / "records.txt").read_text().splitlines():
        if line.startswith("cases "):
            _, group, _ = line.split()
            expected[group] = Counter()
        if line.startswith("factor "):
            _, j, i, d, *rest = line.split()
            expected[group][int(i), d, *map(int, rest)] += 1
    return expected


def main():
    inputs = source()
    assert tuple(map(len, inputs)) == (30, 9)
    expected = reference()
    for group, specs in zip(("single", "shared"), inputs):
        result = cuts(specs)
        print(
            group,
            len(specs),
            "inputs",
            len(list(segments(specs))),
            "distinct segments",
            "formal odd checks",
            sorted(result.items()),
            flush=True,
        )
        observed = summarize(specs, "--verbose" in sys.argv)
        assert observed == expected[group], (
            observed - expected[group],
            expected[group] - observed,
        )
    print("All factor rows agree with records.txt, including multiplicities.")


if __name__ == "__main__":
    main()
