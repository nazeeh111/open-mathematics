"""Exact checks for the depth extremum, independent of polynomial recovery.

Variable i is read from bit i of an assignment. A function is the integer
whose bit at an assignment is the label. All nonconstant truth tables on up
to four variables are grouped by their *minimum* decision tree height.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import sys


def check(test, message):
    if not test:
        raise ArithmeticError(message)


@lru_cache(None)
def expand(n, i, b):
    return tuple((x & ((1 << i)-1)) + (b << i) + ((x >> i) << (i+1))
                 for x in range(1 << (n-1)))


def sub(n, f, i, b):
    return sum(((f >> a) & 1) << j for j, a in enumerate(expand(n, i, b)))


@lru_cache(None)
def height(n, f):
    if f in (0, (1 << (1 << n))-1):
        return 0
    return 1+min(max(height(n-1, sub(n, f, i, b)) for b in range(2))
                 for i in range(n))


@lru_cache(None)
def cubes(n):
    # Generate from ternary words. Stars are unrestricted bits.
    sides = {}
    for word in product((-1, 0, 1), repeat=n):
        sides[word] = sum(1 << x for x in range(1 << n)
                          if all(b < 0 or x >> i & 1 == b for i, b in enumerate(word)))
    return tuple((word, faces, tuple(sides[word[:i]+(-1,)+word[i+1:]]
                                     for i, b in enumerate(word) if b >= 0))
                 for word, faces in sides.items())


def certs(n, f):
    for word, faces, larger in cubes(n):
        label = f & faces
        if label == 0 and all(f & side for side in larger):
            yield 0, word
        elif label == faces and all(f & side != side for side in larger):
            yield 1, word


def profiles(n, f):
    counts = [[0]*(n+1), [0]*(n+1)]
    for b, word in certs(n, f):
        counts[b][n-word.count(-1)] += 1
    return [tuple(c) for c in counts]


def extremal(d, z):
    m = z
    for _ in range(1, d):
        m = max(m+z, m*m+2*z*m)
    return m


def product_gate(f, g, ratio=1):
    # The root chooses disjoint copies. Missing coefficients are zero.
    t = [0]*(len(f)+len(g)-1)
    for i, x in enumerate(f):
        t[i+1] += x
        for j, y in enumerate(g):
            t[i+j] += x*y
    for j, y in enumerate(g):
        t[j+1] += y*ratio
    return t


def value(p, z):
    return sum(x*z**i for i, x in enumerate(p) if x)


def achieve(d, z, ratio=1):
    # The degree profile of an explicit disjoint construction.
    a = [0, 1]
    for _ in range(1, d):
        c = a.copy()
        c[1] += 1
        a = max((c, product_gate(a, a, ratio)), key=lambda p: value(p, z))
    return a


def transitions(groups, ratio=1):
    """Certify the entire positive real line for each observed profile."""
    from math import comb, lcm
    tests = 0
    for d, p in groups:
        # Until the first product step the extremum is j*z. The product
        # wins at z=(j+1)/(j*(j+1+ratio)). It keeps winning because
        # M^2+((1+ratio)z-1)M-z has a unique positive root.
        ends = [Fraction(0)] + [Fraction(j+1, j*(j+1+ratio)) for j in reversed(range(1, d))]
        for a, b in zip(ends, ends[1:]+[None]):
            inside = a+1 if b is None else (a+b)/2
            poly = achieve(d, inside, ratio)
            deg = max(len(p), len(poly))-1
            delta = [(poly[i] if i < len(poly) else 0)-(p[i] if i < len(p) else 0)
                     for i in range(deg+1)]
            # z=(l+rX)/(m*(1+X)) for a finite interval, z=a+X for
            # the last one. Compute the numerator over a positive power.
            m = lcm(a.denominator, 1 if b is None else b.denominator)
            l, r = int(a*m), m if b is None else int(b*m)
            image = [0]*(deg+1)
            for i, x in enumerate(delta):
                for j in range(i+1):
                    factor = x*comb(i, j)*l**(i-j)*r**j*m**(deg-i)
                    for k in range(1 if b is None else deg-i+1):
                        image[j+k] += factor*comb(deg-i, k)
            check(min(image) >= 0, (p, d, a, b, image))
            tests += 1
    return tests


def listing(tree, n, d, r, t):
    """Explicit tree. Leaves are bits. Internal nodes are (bit, left, right)."""
    from itertools import combinations, groupby

    check(0 <= r < d and 0 <= t <= n, "cut or width")
    top = set()

    def visit(node, level):
        check(level <= d, "declared height")
        if type(node) is int:
            check(node in (0, 1), "leaf")
            return
        i, l, u = node
        check(0 <= i < n, "coordinate")
        if level < r:
            top.add(i)
        visit(l, level+1)
        visit(u, level+1)
    visit(tree, 0)
    check(len(top) <= (1 << r)-1, "upper levels")
    k = d-r
    found = []
    visits = terminals = 0

    def disagree(node, values, desired):
        # Explicit stack. Remember earlier pins on each path to ignore
        # impossible leaves when the tree asks a variable twice.
        stack = [(node, values)]
        while stack:
            node, pins = stack.pop()
            if type(node) is int:
                if node != desired:
                    return pins
                continue
            i, l, u = node
            if i in pins:
                stack.append(((l, u)[pins[i]], pins))
            else:
                stack.append((u, {**pins, i: 1}))
                stack.append((l, {**pins, i: 0}))
        return None

    ceiling = 0
    for j in range(min(t, len(top))+1):
        for S in combinations(sorted(top), j):
            for bits in product((0, 1), repeat=j):
                for b in (0, 1):
                    ceiling += k**(t-j)
                    todo = [dict(zip(S, bits))]
                    while todo:
                        pins = todo.pop()
                        visits += 1
                        bad = disagree(tree, pins, b)
                        if bad is None:
                            terminals += 1
                            if all(disagree(tree, {l: w for l, w in pins.items() if l != i}, b)
                                   is not None for i in pins):
                                found.append((b, tuple(pins.get(i, -1) for i in range(n))))
                        else:
                            new = [(i, v) for i, v in bad.items() if i not in pins and i not in top]
                            check(len(new) <= k, "tail length")
                            if not new or len(pins) >= t:
                                terminals += 1
                            else:
                                todo.extend({**pins, i: v ^ 1} for i, v in new)
    check(terminals <= ceiling and visits <= (t+1)*ceiling, "tree search bound")
    return [a for a, _ in groupby(sorted(found))], len(found), visits


def paths():
    from random import Random

    # x=false selects majority(a,b,c); x=true selects a AND b.
    majority = (1, (2, 0, (3, 0, 1)), (2, (3, 0, 1), 1))
    tree = (0, majority, (1, 0, (2, 0, 1)))
    goal = (1, (-1, 1, 1, -1))
    out, raw, visits = listing(tree, 4, 6, 1, 2)
    check(goal in out and raw > len(out), "pin orders")
    # The false branch of the second test here cannot be reached.
    redundant = (0, tree, (0, 0, tree))
    rng = Random(1321)

    def make(d):
        if not d or rng.randrange(7) == 0:
            return rng.randrange(2)
        return rng.randrange(4), make(d-1), make(d-1)

    def label(t, a):
        while type(t) is tuple:
            t = t[1+(a >> t[0] & 1)]
        return t

    checks = 0
    duplicates = 0
    for t, d in [(tree, 6), (redundant, 6)] + [(make(5), 5) for _ in range(64)]:
        f = sum(label(t, a) << a for a in range(16))
        for r in range(d):
            for w in range(5):
                got, before, _ = listing(t, 4, d, r, w)
                wanted = sorted((b, p) for b, p in certs(4, f) if 4-p.count(-1) <= w)
                check(got == wanted, (f, d, r, w))
                duplicates += before-len(got)
                checks += 1
    return dict(cases=checks, repeated_outputs=duplicates, control_before=raw,
                control_after=len(out), control_visits=visits)


def mixed(prices):
    # All-ones is the preferred point. Taking every truth table suffices
    # for arbitrary preferred inputs by coordinate complementation.
    tests = {}
    for v in map(Fraction, ("0", "1/4", "1/2", "3/4", "1")):
        groups = set()
        for d, n, p in prices:
            coeff = [0]*(n+1)
            for (i, j), count in p:
                coeff[i] += count*v**j
            groups.add((d, tuple(coeff)))
        tests[str(v)] = transitions(groups, v)
    return dict(profiles=len(prices), intervals_by_ratio=tests)


def complete():
    # Complete selector tree of height three, using one different bit
    # at every internal vertex. The bottom literals are all positive.
    def evaluate(x, i=0):
        if i >= 3:
            return (x >> i) & 1
        return evaluate(x, 2*i+1+((x >> i) & 1))

    f = sum(evaluate(x) << x for x in range(128))
    counts = Counter()
    incidence = 0
    hist = Counter()
    for sign, word in certs(7, f):
        hist[sign, 7-word.count(-1)] += 1
        incidence += 1 << word.count(-1)
        for x in range(128):
            if all(v < 0 or ((x >> i) & 1) == v for i, v in enumerate(word)):
                check(evaluate(x) == sign, "prediction")
                counts[x] += 1
    check(len(counts) == 128 and sum(counts.values()) == incidence, "all anchors")
    observed = Counter(counts.values())
    check(incidence <= 4*128 and max(counts.values()) == 6 and min(counts.values()) == 1,
          "point versus mean")
    seq = [1]
    for _ in range(6):
        seq.append(seq[-1]*(1+seq[-1]))
    for d in range(3, 13):
        m = 1 << (d-2)
        check((1 << m)+1 <= Fraction(9, 4)**m, "strict lower-bound comparison")
    return dict(inputs=128, reasons=dict(sorted(observed.items())),
                two_sided_mean=str(Fraction(incidence, 128)),
                minimum_proposed=5, one_point_maximum=seq,
                widths_by_sign=[[hist[b, j] for j in range(8)] for b in (0, 1)])


def exhaustive():
    groups = Counter()
    prices = set()
    population = []
    for n in range(5):
        counts = Counter()
        for f in range(1 << (1 << n)):
            d = height(n, f)
            counts[d] += 1
            both = profiles(n, f)
            if not d:
                check(sorted(c[0] for c in both) == [0, 1] and
                      sum(map(sum, both)) == 1, "empty certificate")
                continue
            for p in both:
                groups[d, p] += 1
            by_sign = [Counter(), Counter()]
            for sign, word in certs(n, f):
                by_sign[sign][n-word.count(-1), word.count(0)] += 1
            for profile in by_sign:
                prices.add((d, n, tuple(sorted(profile.items()))))
            for r in range(d):
                k = d-r
                scale = k**n
                left = sum(sum(c*k**(n-i) for i, c in enumerate(p)) for p in both)
                check(left * k**(2**r-1) <= 2 * (k+2)**(2**r-1) * scale,
                      ("prefix count", n, f, r))
        population.append([counts[h] for h in range(n+1)])
    weights = tuple(Fraction(s) for s in
                    ("1/8", "1/4", "1/3", "3/8", "2/5", "1/2", "2/3", "1", "5/4", "2"))
    tight = []
    for z in weights:
        exact = {d: extremal(d, z) for d in range(1, 9)}
        attained = Counter()
        for (d, p), count in groups.items():
            got = value(p, z)
            check(got <= exact[d], (p, d, z))
            if got == exact[d]:
                attained[d] += count
        for d in exact:
            check(value(achieve(d, z), z) == exact[d], "recursive construction")
        tight.append(dict(weight=str(z), equalities=[attained[d] for d in range(1, 5)]))
    return dict(by_dimension_and_height=population, label_cases=sum(groups.values()),
                different_profiles=len(groups), attained=tight, construction_through=8,
                whole_intervals=transitions(groups), two_weights=mixed(prices))


def shared():
    # root chooses (a AND b) or (a AND c).
    f = sum(1 << x for x in range(16)
            if x >> 1 & 1 and x >> (3 if x & 1 else 2) & 1)
    z = Fraction(1, 2)
    child = [value(profiles(3, sub(4, f, 0, b))[1], z) for b in (0, 1)]
    omit = [w for b, w in certs(4, f) if b and w[0] < 0]
    observed = sum(z**(4-w.count(-1)) for w in omit)
    check(omit == [(-1, 1, 1, 1)] and observed > child[0]*child[1], "shared input")
    return dict(omitting_root=str(observed), product=str(child[0]*child[1]))


def rows():
    trials = []
    for d in range(1, 65):
        for t in range(1, d+1):
            r = (t-1).bit_length()
            k = d-r
            check(2**r >= t and k >= 1, "row selector")
            if d >= 6:
                check(d <= 2*k and 2**r <= 2*t, "uniform constant")
            p = Fraction(1, k)
            m = extremal(d, p)
            check(m <= (1+2*p)**(2**r-1), "power estimate")
            if t == d and d in (4, 8, 16, 32, 64):
                trials.append(dict(d=d, t=t, k=k, rows_lower=k**t))
    return trials


def verify():
    return dict(census=exhaustive(), shared=shared(), addresses=rows(), search=paths(),
                complete_tree=complete())


if __name__ == "__main__":
    result = json.dumps(verify(), indent=2, sort_keys=True)+"\n"
    file = Path(__file__).with_suffix(".json")
    if sys.argv[1:] == ["--write"]:
        file.write_text(result)
    check(file.read_text() == result, "stale depth certificate")
    print(result, end="")
