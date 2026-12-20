"""Independent audit of sections 3 and 4 of fourpoles, starting at lists4.txt.

Run python3 -B audit/mirrors_check.py [path/to/10-golay-pairs] [--compare]. The main
enumeration uses only lists4.txt, then checks the saved records. --compare
also compares the handoff to the factor code with the pinned Python files.
Uses only the standard library, with assertions enabled.
"""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import gcd, lcm, prod
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

default = Path(__file__).resolve().parents[2]
paths = [arg for arg in sys.argv[1:] if arg != "--compare"]
root = Path(paths[0]) if paths else default


def checked(name, digest):
    data = (root / name).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected {name} file")
    return data.decode()


def read():
    lines = checked(
        "poles170/lists4.txt",
        "caf04ce0c1d403075ddcd79d62c35bb48d1955979bc26ab5b05f0cebbacf2b2a",
    )
    for lineno, line in enumerate(lines.splitlines()[6:]):
        i, h, mod3, *entries = line.split()
        w = tuple(map(Q, entries))
        assert int(i) == lineno and sum(bool(primes(x.denominator)) for x in w) == 4
        assert prod(1 + x * x for x in w) * 2 ** int(h) == 85
        assert all(x.denominator % 3 for x in w)
        assert sum(x.numerator % 3 != 0 for x in w) + int(h) == int(mod3)
        assert int(mod3) >= 8 and int(mod3) % 2 == 0
        yield lineno, int(h), w


def primes(n):
    result = set()
    for p in range(2, n + 1):
        if n % p == 0:
            if p > 2:
                result.add(p)
            while n % p == 0:
                n //= p
        if n == 1:
            break
    return result


def order(n, p):
    return 0 if n % p else 1 + order(n // p, p)


def level(x, p):
    return order(x.numerator**2 + x.denominator**2, p)


def val(x, mod):
    return x.numerator * pow(x.denominator, -1, mod) % mod


def sections(w, p):
    """Use the rightmost permitted cut. Each output lists singular endpoints and poles."""
    endpoints = [j for j, x in enumerate(w) if level(x, p)]
    poles = [j for j, x in enumerate(w) if x.denominator % p == 0]
    pending = [(endpoints, poles)]
    while pending:
        s, h = pending.pop()
        assert s[0] < h[0] <= h[-1] < s[-1]
        total = sum(order(w[t].denominator, p) for t in h)
        cuts = [x for x in s if h[0] < x < h[-1] and level(w[x], p) >= total]
        if cuts:
            i = s.index(cuts[-1])
            pending.append((s[: i + 1], [x for x in h if x < s[i]]))
            pending.append((s[i:], [x for x in h if x > s[i]]))
        else:
            yield s, h


def alternatives(w):
    """A gap is (prime, left, right, tuple of poles)."""
    choices = []
    for p in sorted(set.union(*(primes(x.denominator) for x in w))):

        def special(side):
            return [
                min(u, p - u) for j in side if (u := val(w[j], p)) not in (0, 1, p - 1)
            ]

        for s, h in sections(w, p):
            gaps = []
            for l, r in zip(s, s[1:]):
                holes = tuple(x for x in h if l < x < r)
                if not holes:
                    continue
                if len(holes) == 1:
                    (j,) = holes
                    if special(range(l, j)) != special(range(r, j, -1)):
                        continue
                gaps.append((p, l, r, holes))
            if len(h) == 2:
                middle = [x for x in s if h[0] < x < h[1]]
                simple = [x for x in h if order(w[x].denominator, p) == 1]
                if (
                    len(middle) == 1
                    and len(simple) == 2
                    and level(w[middle[0]], p) == 1
                ):
                    return []
                if len(middle) >= 2 and simple:
                    for x in simple:
                        choices.append([g for g in gaps if x not in g[-1]])
                    continue
            choices.append(gaps)
    return list(product(*choices))


def cap(w, h):
    """Maximum number of disjoint pairs of equal delays."""
    x, t = Q(2 ** (len(w) + h), 85), 0
    while x >= Q(4, 3):
        t += 1
        x *= Q(3, 4)
    return t


def compositions(total, slots):
    if total < 0:
        return
    if slots == 1:
        yield (total,)
    else:
        for x in range(total + 1):
            for tail in compositions(total - x, slots - 1):
                yield (x,) + tail


def placements(w, h, gaps):
    """Enumerate each reflection separately, then join on actual shared gap counts."""
    partial = [{}]
    for p, l, r, (j,) in gaps:
        L, R = range(j - 1, l - 1, -1), range(j + 1, r + 1)
        zeros = sum(val(w[x], p) == 0 for x in (*L, *R))

        def sides(side, t):
            residues = [min(val(w[x], p), p - val(w[x], p)) for x in side]
            for counts in compositions(t - sum(map(bool, residues)), len(side)):
                values = []
                for a, b in zip(counts, residues):
                    values.extend([1] * a)
                    if b:
                        values.append(b)
                yield values, counts

        options = []
        for t in range(1, cap(w, h) + zeros + 1):
            for (A, u), (B, v) in product(sides(L, t), sides(R, t)):
                if A == B:
                    options.append(dict(zip(range(l, r), u[::-1] + v)))
        partial = [
            a | b
            for a in partial
            for b in options
            if all(a[x] == b[x] for x in a.keys() & b.keys())
        ]
    for counts in partial:
        yield tuple(counts.get(x, 0) for x in range(len(w) - 1))


class Trial:
    """Delay indices start at the rotation to their left."""

    def __init__(self, w, counts):
        self.w, self.counts = w, counts
        self.pos = tuple(i + sum(counts[:i]) for i in range(len(w)))
        self.g = tuple(y for x, n in zip(w, counts + (0,)) for y in (x,) + (Q(1),) * n)
        self.weight = prod(1 + x * x for x in self.g)
        self.rows, self.signs = [], []
        self.free = set(self.pos[:-1])
        self.blocks = list(range(len(self.g) - 1))

    def equal(self, lhs, rhs):
        row = [0] * len(self.blocks)
        for t in lhs:
            row[t] += 1
        for t in rhs:
            row[t] -= 1
        self.rows.append(tuple(row))
        if len(lhs) == len(rhs) == 1:
            a, b = self.blocks[lhs[0]], self.blocks[rhs[0]]
            self.blocks = [b if x == a else x for x in self.blocks]

    def opposite(self, x, y, p):
        z = val(-self.g[x] / self.g[y], p)
        assert z in (1, p - 1)
        self.signs.append((x, y, 1 if z == 1 else -1))

    def mirror(self, p, l, r, poles):
        (j,) = poles
        a, b, c = self.pos[l], self.pos[r], self.pos[j]
        self.free.difference_update(range(a, b))
        left = [c] + [x for x in range(c - 1, a - 1, -1) if val(self.g[x], p)]
        right = [c] + [x for x in range(c + 1, b + 1) if val(self.g[x], p)]
        assert len(left) == len(right)
        for i in range(1, len(left)):
            self.opposite(left[i], right[i], p)
            self.equal(range(left[i], left[i - 1]), range(right[i - 1], right[i]))

    def enough(self, values):
        return 2 * prod(q + 1 for q in Counter(values).values()) >= self.weight

    def signs_allowed(self):
        """Solve the sign comparisons component by component by graph traversal."""
        graph = [[] for _ in self.g]
        for i, j, d in self.signs:
            graph[i].append((j, d))
            graph[j].append((i, d))
        fixed, components = {}, []
        for i in range(len(graph)):
            if i in fixed:
                continue
            active = [(i, 1)]
            cluster = []
            while active:
                x, s = active.pop()
                if x in fixed:
                    if fixed[x] != s:
                        return []
                    continue
                fixed[x] = s
                cluster.append(x)
                active.extend((t, s * v) for t, v in graph[x])
            components.append(cluster)
        out = []
        for flips in product((1, -1), repeat=len(components) - 1):
            choice = fixed.copy()
            for x, component in zip(flips, components[1:]):
                for t in component:
                    choice[t] *= x
            out.append(tuple(choice[t] for t in range(len(graph))))
        return out


def primitive(v):
    d = gcd(*v) or 1
    return tuple(t // d for t in v)


def forms(n, equations):
    """Integral kernel basis over Q by fraction-free elimination.

    Return one linear form per delay. These may have negative coefficients.
    A positive feasible point makes the positive cone span the kernel.
    """
    rows = list(equations)
    pivots = {}
    for j in range(n):
        k = len(pivots)
        t = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if t is None:
            continue
        rows[k], rows[t] = rows[t], rows[k]
        pivots[j] = k
        p = rows[k]
        for i, r in enumerate(rows):
            if k != i and r[j]:
                rows[i] = primitive([p[j] * x - r[j] * y for x, y in zip(r, p)])
    size = lcm(*(rows[i][j] for j, i in pivots.items()))
    free = [t for t in range(n) if t not in pivots]
    result = []
    for j in range(n):
        if j in pivots:
            r = rows[pivots[j]]
            result.append(tuple(-r[t] * (size // r[j]) for t in free))
        else:
            result.append(tuple(size * int(t == j) for t in free))
    return tuple(result)


def positive(vectors):
    """Produce strictly positive integer delays by Fourier-Motzkin elimination."""

    def solve(rows, n):
        if any(not any(v) for v in rows):
            return None
        if all(sum(v) > 0 for v in rows):
            return [Q(1)] * n
        lo = [v for v in rows if v[-1] > 0]
        hi = [v for v in rows if v[-1] < 0]
        projected = {v[:-1] for v in rows if v[-1] == 0}
        for a, b in product(lo, hi):
            projected.add(
                primitive([a[-1] * y - b[-1] * x for x, y in zip(a[:-1], b[:-1])])
            )
        u = solve(projected, n - 1)
        if u is None:
            return None

        def bound(v):
            return -sum(x * y for x, y in zip(v, u)) / Q(v[-1])

        L = max(map(bound, lo), default=None)
        H = min(map(bound, hi), default=None)
        if L is not None and H is not None:
            return u + [(L + H) / 2]
        return u + [L + 1 if L is not None else H - 1 if H is not None else Q(1)]

    point = solve(set(vectors), len(vectors[0]))
    if point is None:
        return None
    scale = lcm(*(x.denominator for x in point))
    delays = [sum(x * int(scale * y) for x, y in zip(v, point)) for v in vectors]
    assert min(delays) > 0
    return primitive(delays)


def step_sizes(vectors):
    """Encode signed forms injectively on subset sums by mixed radices.

    The width in a coordinate is at most the sum of its absolute coefficients.
    Equality of integers implies equality of the first digit by this bound,
    then of each successive digit by division, even for negative exponents.
    """
    base = 1
    sizes = [0] * len(vectors)
    for direction in zip(*vectors):
        sizes = [x + base * y for x, y in zip(sizes, direction)]
        base *= 1 + sum(map(abs, direction))
    return sizes


def row_histogram(word, sizes):
    """Multiply the first row from left to right. Reversal gives column magnitudes."""
    A, B = {0: 1}, {}
    energy = 1
    for x, shift in zip(word, sizes + [0]):
        d, u = x.denominator, x.numerator
        energy *= d * d + u * u
        a, b = {}, {}
        for i, v in A.items():
            y = B.get(i, 0)
            if c := d * v + u * y:
                a[i] = c
            if c := d * y - u * v:
                b[i + shift] = c
        for i, y in B.items():
            if i not in A:
                a[i] = u * y
                b[i + shift] = d * y
        A, B = a, b
    hist = Counter(map(abs, A.values())) + Counter(map(abs, B.values()))
    assert sum(n * c * c for c, n in hist.items()) == energy
    return hist


def passes(z, signs, sizes):
    word = [x * s for x, s in zip(z.g, signs)]
    D = prod(x.denominator for x in word)
    hist = Counter({1: 1})
    start = 0
    for end in sorted(z.free) + [len(z.g) - 1]:
        other = row_histogram(word[start : end + 1], sizes[start:end])
        merged = Counter()
        for x, n in hist.items():
            for y, m in other.items():
                merged[x * y] += n * m
        hist = merged
        start = end + 1
    if sum(hist.values()) + hist[D] < 2 * z.weight:
        return False
    for u in (1, 3, 5, 7, 15, 33, 77, 161):
        score = sum(n * min(u * x % (2 * D), -u * x % (2 * D)) for x, n in hist.items())
        if score < D * z.weight:
            return False
    return True


def results(z, vectors):
    """Cache only equivalent adjacent sign changes modulo the integer kernel rows."""
    sizes = step_sizes(vectors)
    changes = {0}
    for direction in zip(*vectors):
        mask = sum((v % 2) << j for j, v in enumerate(direction))
        changes |= {x ^ mask for x in changes}
    values = {}
    signs = z.signs_allowed()
    tested = successes = 0
    for s in signs:
        key = sum((a != b) << j for j, (a, b) in enumerate(zip(s, s[1:])))
        if key not in values:
            ok = passes(z, s, sizes)
            tested += 1
            values.update((key ^ x, ok) for x in changes)
        successes += values[key]
    return len(signs), tested, successes


def doubles(z, gaps):
    """Extra local tests derived from each actual cut, without list-index cases."""
    p, w = 5, z.w
    js = [i for i, t in enumerate(w) if order(t.denominator, p) == 2]
    if not js:
        return True
    (j,) = js
    ((s, poles),) = [(s, h) for s, h in sections(w, p) if j in h]
    assert (p, j - 1, j + 1, (j,)) in gaps
    a, b = sorted(level(w[x], p) for x in (j - 1, j + 1))
    remaining = [x for x in poles if x != j]
    if remaining:
        (t,) = remaining
        assert order(w[t].denominator, p) == 1
        l = max(x for x in s if x < t)
        r = min(x for x in s if x > t)
        assert r < j - 1 or l > j + 1
    if a == 1 and b > 1:
        return False
    if b == 1:
        assert not remaining
        l = max(x for x in s if x < j - 1)
        r = min(x for x in s if x > j + 1)
        assert (l, r) == (j - 2, j + 2)
    elif remaining:
        assert (l, r) == (t - 1, t + 1)
    else:
        return True
    # One known empty word forces the previously uncovered mate to be empty too.
    assert z.counts[l] == z.counts[r - 1] == 0
    x, y = z.pos[l], z.pos[r] - 1
    assert x not in z.free or y not in z.free
    z.opposite(x, y + 1, p)
    z.equal([x], [y])
    z.free.difference_update((x, y))
    return True


def joins(z, l, r, k, n, consumed, mode, allowed):
    """Fold W P^{-1} U using symbolic delays and signed rotation indices."""

    def slots(x):
        start, end = z.pos[x : x + 2]
        return list(range(start, end)), list(range(start + 1, end))

    U, us = slots(l)
    V, vs = slots(l + 1)
    W, ws = slots(r - 1)
    assert len(us) == k and len(ws) == n
    z.free.difference_update(range(z.pos[l], z.pos[r]))
    z.opposite(z.pos[l], z.pos[r], 5)
    z.equal(U, W)
    if mode != "middle":
        (sign,) = allowed
        z.signs.append((z.pos[l + 1], z.pos[r - 1], sign))
    for t in range(consumed):
        z.equal([W.pop()], [U.pop(0)])
        terminal = mode == "sum" and t + 1 == consumed
        z.signs.append((ws.pop(), us.pop(0), 1 if terminal else -1))
    # Each remaining delay is the difference of two sums. Each sign
    # is indexed by its position before the final transposition.
    if mode == "middle":
        delays = [([v], []) for v in W + U]
        signs = ws + [None] + us
    else:
        w, u = W.pop(), U.pop(0)
        if mode == "sum":
            seam = ([w, u], [])
        elif mode == "left":
            seam = ([u], [w])
            ws[-1] *= -1
        else:
            assert mode == "right"
            seam = ([w], [u])
            us[0] *= -1
        delays = [([v], []) for v in W] + [seam] + [([v], []) for v in U]
        signs = ws + us
    assert len(delays) == len(V) and len(signs) == len(vs)
    for v, (a, b) in zip(reversed(V), delays):
        z.equal([v] + b, a)
    for v, s in zip(reversed(vs), signs):
        if s is not None:
            z.signs.append((v, abs(s), -1 if s > 0 else 1))


def common(w, h, gaps):
    ((p, l, r, holes),) = [g for g in gaps if len(g[-1]) > 1]
    assert r == l + 3 and holes == (l + 1, r - 1)
    assert all(order(w[j].denominator, p) == 1 for j in holes)
    ((s, inside),) = [(s, v) for s, v in sections(w, p) if holes[0] in v]
    assert tuple(inside) == holes
    low, high = sorted(level(w[j], p) for j in (l, r))
    if low == 1 and high > 1:
        return
    assert p == 5
    outer = high == 1
    singles = [g for g in gaps if len(g[-1]) == 1]
    assert sorted((a, b, j) for _, a, b, (j,) in singles) == [
        (l - 2, l, l - 1),
        (l - 1, l + 1, l),
    ]
    if outer:
        assert l - 1 in s and r + 1 in s
    G = 3 + int(outer)
    u, v = [val(p * w[t], p) for t in holes]
    # Evaluate diagonal and extreme equations directly for all endpoint
    # signs and all four projective matrices. The central H case is relaxed.
    angles = set()
    for a, b in ((1, 0), (0, 1), (1, 1), (1, -1)):
        for x, y in product((1, -1), repeat=2):
            S, T = val(x * w[l], p * p), val(y * w[r], p * p)
            if (S + T) % p == 0 and (a * (1 - S * T) - b * (S + T)) % (p * p) == 0:
                angles.add((a, b, S % p))
    assert {(a, b) for a, b, _ in angles} == (
        {(1, 0)} if outer else {(1, 0), (0, 1), (1, 1), (1, -1)}
    )
    for k, n in product(range(cap(w, h) + 1), repeat=2):
        kinds = {}
        for a, b, S in angles:
            allowed = {
                t
                for t in (-1, 1)
                if (t * v * (a + b * S) * 2**n - u * (a - b * S) * 2**k) % p == 0
            }
            if not allowed:
                continue
            if a and b:
                kinds[(0, "middle")] = {-1, 1}
            elif a:
                kinds[(0, "sum")] = allowed
            else:
                for m in range(min(k, n) + 1):
                    if m:
                        kinds[m, "sum"] = allowed
                    if n > m:
                        kinds[m, "left"] = allowed
                    if k > m:
                        kinds[m, "right"] = allowed
        for (m, mode), allowed in sorted(kinds.items()):
            middle = mode == "middle"
            groups = (
                [G + 1] * (k + middle)
                + [2] * (n - m + middle)
                + ([] if middle else [G])
            )
            if prod(x + 1 for x in groups) * 2 ** (len(w) + h) < 85 * 2 ** sum(groups):
                continue
            counts = [0] * (len(w) - 1)
            counts[l - 2 : r] = [k, k, k, k + n - 2 * m + middle, n]
            if outer:
                counts[r] = k
            z = Trial(w, tuple(counts))
            for single in singles:
                z.mirror(*single)
            if outer:
                z.opposite(z.pos[l - 1], z.pos[r + 1], p)
                left, right = z.pos[l - 1], z.pos[r + 1]
                z.free.difference_update(range(left, right))
                for t in range(k + 1):
                    z.equal([left + t], [right - t - 1])
                    if t:
                        z.signs.append((left + t, right - t, -1))
            joins(z, l, r, k, n, m, mode, allowed)
            yield (k, n, m, mode), z


def verify_angles(z, delays, key, pair):
    """Test the actual matrix U J V J W on one positive point for every sign."""
    p, l, r, (j, t) = pair
    k, n, m, mode = key
    left, right = z.pos[l], z.pos[r]
    span = sum(delays[left:right])
    assert span % 2 == 0
    # Base exceeds twice the path count, so a monomial test at this
    # positive integer is exact for the chosen integer delay specialization.
    base = 2 ** (right - left + 2)

    def matrix(signs, x):
        a, b, c, d = 1, 0, 0, 1
        for i in range(left, right):
            power = x ** delays[i]
            b, d = b * power, d * power
            if i + 1 < right:
                if z.g[i + 1] == 1:
                    s = signs[i + 1]
                    a, b, c, d = a + s * b, b - s * a, c + s * d, d - s * c
                else:
                    assert i + 1 in (z.pos[j], z.pos[t])
                    a, b, c, d = b, -a, d, -c
        return a, b, c, d

    count = relaxed = 0
    for s in z.signs_allowed():
        count += 1
        unit = matrix(s, 1)
        assert matrix(s, base) == tuple(v * base ** (span // 2) for v in unit)
        a, b, c, d = unit
        assert a == d and b == -c and (a or c)
        if mode == "middle":
            assert abs(a) == abs(c)
        elif mode == "sum" and not m:
            assert c == 0
        else:
            assert a == 0
        S, T = (val(s[z.pos[x]] * z.w[x], p * p) for x in (l, r))
        u, v = (val(s[z.pos[x]] * p * z.w[x], p) for x in (j, t))
        assert (S + T) % p == (a * (1 - S * T) - c * (S + T)) % (p * p) == 0
        if (v * (a + c * S) * 2**n - u * (a - c * S) * 2**k) % p:
            assert mode == "middle"
            relaxed += 1
    return count, relaxed


def signature(z):
    return (
        z.g,
        tuple(sorted(z.free)),
        forms(len(z.g) - 1, z.rows),
        tuple(sorted(z.signs_allowed())),
    )


def replay():
    records, templates, handoff, survivors = {}, {}, {}, []
    counts = Counter()
    initial, common_levels = {}, {}
    dropped = Counter()
    for i, h, w in read():
        counts["lists"] += 1
        choices = alternatives(w)
        if not choices:
            continue
        (selection,) = choices
        initial[i] = tuple(sorted(selection))
        shared = [g for g in selection if len(g[-1]) > 1]
        name = "shared" if shared else "single"
        counts[f"{name} lists"] += 1
        if shared:
            ((p, l, r, _),) = shared
            common_levels[i] = (level(w[l], p), level(w[r], p))
            trials = common(w, h, selection)
        else:
            trials = ((d, Trial(w, d)) for d in placements(w, h, selection))
        for label, z in trials:
            if not shared:
                counts["single count assignments"] += 1
                for gap in selection:
                    z.mirror(*gap)
                if not z.enough(z.blocks):
                    continue
            vectors = forms(len(z.g) - 1, z.rows)
            point = positive(vectors)
            if not shared and not point:
                continue
            key = (name, i, label)
            assert key not in records
            templates[key] = signature(z)
            counts[f"{name} trials"] += 1
            if not point:
                records[key] = "empty"
                continue
            assert all(not sum(x * y for x, y in zip(point, row)) for row in z.rows)
            if shared:
                total, relaxed = verify_angles(z, point, label, shared[0])
                counts["angle checks"] += total
                counts["relaxed middle signs"] += relaxed
                if not z.enough(vectors):
                    records[key] = "count"
                    continue
            signs, tested, success = results(z, vectors)
            records[key] = (len(z.g), z.weight, signs, tested, success)
            counts[f"{name} sign assignments"] += signs
            counts[f"{name} coefficient tests"] += tested
            counts[f"{name} successful signs"] += success
            if not success:
                continue
            counts[f"{name} passing"] += 1
            if not shared and not doubles(z, selection):
                dropped[i] += 1
                continue
            counts[f"{name} handoff"] += 1
            handoff[key] = signature(z)
            survivors.append((i, label, tuple(sorted(z.free))))
    print("Initial alternatives", len(initial))
    print("Common gap valuations", common_levels)
    print("Double-pole rejections", dict(dropped))
    for key, total in sorted(counts.items()):
        print(key, total)
    print("Remaining (list, configuration, free gaps)")
    for survivor in sorted(survivors):
        print(*survivor)
    assert counts["lists"] == 72
    return initial, records, templates, handoff


def parse_records(text):
    out = {}
    for line in text.splitlines():
        fields = line.split()
        if fields[0] == "indices":
            initial = set(map(int, fields[3:]))
            continue
        if fields[0] == "single":
            d, stats = line.split("(", 1)[1].split(")")
            label = tuple(map(int, d.split(",")))
            stats = stats.split()
        elif fields[0] == "shared":
            label = tuple(map(int, fields[2:5])) + (fields[5],)
            stats = fields[6:]
        else:
            continue
        key = (fields[0], int(fields[1]), label)
        assert key not in out
        if len(stats) == 1:
            out[key] = stats[0]
        else:
            n, _, weight, signs, tests, success = stats
            out[key] = (int(n), Q(weight), int(signs), int(tests), int(success))
    return initial, out


def compare_records(initial, records, text):
    ids, expected = parse_records(text)
    assert set(initial) == ids
    assert records.keys() == expected.keys(), records.keys() ^ expected.keys()
    for key, row in records.items():
        assert expected[key] == row, (key, expected[key], row)
    print("Matched all recorded template outcomes", len(records))


def compare_source(initial, records, templates, handoff):
    """Only called after independent reconstruction and checks against records."""
    import contextlib
    import io

    for name, digest in {
        "fourpoles/mirrors.py": "b45488ec7bf438a07d53f5c5b7759747a8a9e19e0873dfdc715b5f25b0a742be",
        "fourpoles/paired.py": "e89e638f2044947787170066f6e7ae4cad3812e6f7b050574c03d44c80cf5007",
        "poles170/positions.py": "1cfa1fd6c23194315b8ebd0c47aebda54107bf9eb74ab8166a3de8fe51ea79b2",
        "poles170/magnitudes.py": "e933b17d23dd1855b7fa71715d549b0a095f7ef94715875e32be0280c28718ba",
        "poles170/delays.py": "229ac708808f1b9cae5ccc9cfccb2a4947ad6a772552a324c9807e8561c90bab",
        "threepoles/arithmetic.py": "058371d683fdcdb8b64a0a0506a8c38a05c98396c34890fb5b82407757d56231",
    }.items():
        checked(name, digest)
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(root.resolve() / "fourpoles"))
    import mirrors
    import paired

    def native(g, links, rows, free):
        n = len(g) - 1
        vectors = forms(n, rows)
        rays = mirrors.initial(n, rows)
        assert rays and all(any(col) for col in zip(*rays))
        assert all(all(v >= 0 for v in r) and gcd(*r) == 1 for r in rays)
        assert all(not sum(x * y for x, y in zip(r, eq)) for r in rays for eq in rows)
        assert len(forms(n, rays)[0]) + len(vectors[0]) == n
        signs = [
            tuple(1 if x > 0 else -1 for x, _ in s) for s in mirrors.signed(g, links)
        ]
        return tuple(g), tuple(sorted(free)), vectors, tuple(sorted(signs))

    got = {}
    for i, _, _, c in mirrors.allwords(4):
        assert i not in got
        got[i] = tuple(
            sorted((p, a, b, (j,) if isinstance(j, int) else j) for p, a, j, b in c)
        )
    assert got == initial
    seen = set()
    for i, _, _, _, d, g, _, links, rows, spans, _, _ in mirrors.trials():
        free = set(range(len(g) - 1)).difference(*(range(a, b) for a, b in spans))
        key = ("single", i, tuple(d))
        assert key not in seen and native(g, links, rows, free) == templates[key], key
        seen.add(key)
    for i in paired.data4:
        for kind in paired.shapes(i):
            g, links, rows, free, _ = paired.build(*kind)
            key = ("shared", i, kind[1:])
            assert key not in seen and native(g, links, rows, free) == templates[key], (
                key
            )
            seen.add(key)
    assert seen == templates.keys()
    print(
        "Matched all source templates, sign sets, delay spaces and free gaps", len(seen)
    )
    log = io.StringIO()
    with contextlib.redirect_stdout(log):
        sources = {"single": list(mirrors.simple()), "shared": list(paired.paired())}
    assert (
        parse_records(
            "indices with alternatives "
            + " ".join(map(str, got))
            + "\n"
            + log.getvalue()
        )[1]
        == records
    )
    for name, specs in sources.items():
        expected = Counter(
            (i, value) for (kind, i, _), value in handoff.items() if kind == name
        )
        actual = Counter(
            (i, native(g, links, rows, free)) for i, _, g, links, rows, free in specs
        )
        assert expected == actual, (name, expected.keys() ^ actual.keys())
        print("Matched handoff", name, len(specs))


if __name__ == "__main__":
    state = replay()
    saved = checked(
        "fourpoles/records.txt",
        "bb0b0c6d1dd1d01e18bdf554366f17c72c30bfab62d5b8727b11f047662ae94f",
    )
    compare_records(state[0], state[1], saved)
    if "--compare" in sys.argv:
        compare_source(*state)
