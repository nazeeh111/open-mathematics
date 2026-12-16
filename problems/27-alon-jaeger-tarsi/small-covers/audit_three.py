"""Independent syndrome and coset checks for the three-surplus argument. Run without -O."""
import ast
import json
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import ceil, comb, prod
from pathlib import Path

DATA = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run without -O to enable checks")


@cache
def poly(n, a):
    terms = [1]
    for i in range(n):
        r = -1 if i < a else 4
        terms.append(0)
        for j in range(i + 1, 0, -1):
            terms[j] += r * terms[j - 1]
    return terms


def ordinary():
    expected = {
        (8, 5, 2, "-W"): Q(-1588, 3),
        (10, 6, 2, "-W"): -1756,
        (13, 5, 7, "V"): 792,
        (15, 6, 8, "V"): Q(8344, 25),
        (17, 7, 8, "W"): Q(6322, 81),
        (19, 8, 8, "V"): Q(1062396, 3041),
        (24, 11, 9, "V"): Q(108635489882, 153107945),
    }
    tree = ast.parse((DATA / "three_counts.py").read_text())
    cases, = [node.value.elts for node in tree.body if isinstance(node, ast.Assign)
              and getattr(node.targets[0], "id", "") == "CASES"]
    for case in cases:
        n, t, d, goal, s, c = map(ast.literal_eval, case.elts[:6])
        assert s > 0 and len(c) <= n + 1
        f = [sum(x * y for x, y in zip(poly(n, a), c)) for a in range(n + 1)]
        assert max(f[d:n]) <= 0
        if goal == "V":
            assert c[5] == -s and all(x >= 0 for x in c[6:])
            s *= 5**t
        else:
            assert all(x >= 0 for x in c[5:]) and f[n] <= (s if goal == "W" else -s)
        result = Q(c[0] * 5**t - f[0], s)
        assert result == expected.pop((n, t, d, goal))
        print(n, goal, result)
    assert not expected


def local(columns):
    """Count local evaluations by syndrome. Enumerate cosets using last two columns."""
    n = len(columns)
    (a, b), (c, d) = columns[-2:]
    assert (a*d - b*c) % 5
    states = Counter({(0, 0, 0): 1})
    for p, q in columns:
        step = Counter()
        for (x, y, w), count in states.items():
            for t in range(5):
                step[(x + t*p) % 5, (y + t*q) % 5, w + (t != 0)] += count
        states = step
    margin = [states[0, 0, i] for i in range(n + 1)]
    assert sum(margin) == 5**(n - 2)
    hits = [[tuple(int((u*p + v*q + t) % 5 != 0) for u, v in product(range(5), repeat=2))
             for t in range(5)] for p, q in columns]
    hist = set()
    for r in product(range(5), repeat=n-2):
        weights = Counter(map(sum, zip(*(h[t] for h, t in zip(hits, r + (0, 0))))))
        hist.add(tuple(weights[j] for j in range(n + 1)))
    return margin, hist


def split():
    data = json.loads((DATA / "three_local.json").read_text())
    types = [[(1, 0), (0, 1)] + [(1, i) for i in range(1, 5)],
             [(1, 0)]*2 + [(0, 1)]*2 + [(1, 1)]*2 + [(1, 2)],
             [(1, 0)]*2 + [(0, 1)]*2 + [(1, j) for j in (1, 2, 3)]]
    floors = ({6: 75, 7: 150}, {6: 29, 8: 74}, {6: 25, 8: 4})
    scale = 10**30
    for kind, columns in enumerate(types):
        l = len(columns)
        I = range(l + 1)
        margin, hist = local(columns)
        if kind == 1:
            for slope in (3, 4):
                assert local(columns[:-1] + [(1, slope)]) == (margin, hist)
        assert len(hist) == (6, 29, 32)[kind]
        H, = [h for h in hist if h[0]]
        assert [sum(x*poly(l, a)[i] for a, x in enumerate(H)) for i in I] == [25*v for v in margin]
        for m, bound in floors[kind].items():
            b = 2*m + 3 - l
            J = range(b + 1)
            coeff = data.pop(f"{m}-{l}-{kind}")
            assert all(type(a) is int for a in coeff)
            # Build each variable's interval and its objective coefficient.
            W, N = {}, {}
            for a, c in product(I, J):
                if a+c == 0:
                    W[a, c] = (1, 1)
                elif a+c >= l+1:
                    W[a, c] = (0, min(5**m, comb(b, c)*4**c))
            N[0, H] = (1, 1)
            for j, h in product(range(2, b+1), hist):
                if j+next(i for i, count in enumerate(h) if count) >= 5:
                    N[j, h] = (0, min(5**(m+1), comb(b, j)*4**j))
            residual = Counter({(l, b): scale})
            multipliers = iter(coeff)
            for i, j in product(I, J):
                y = next(multipliers)
                for a, c in W:
                    residual[a, c] -= y * poly(l, a)[i] * poly(b, c)[j]
                for k, h in N:
                    if k == j:
                        residual[k, h] += y * 5**m * h[i]
            total = 0
            for i in I:
                y = next(multipliers)
                total += y * margin[i] * 5**(m - l + 2)
                for a, c in W:
                    if a == i:
                        residual[a, c] -= y
            for i in I:
                y = next(multipliers)
                total += y * comb(l, i)*4**i * 5**(m + 3 - l)
                for j, h in N:
                    residual[j, h] -= y * h[i]
            assert list(multipliers) == []
            for col, (lo, hi) in (W | N).items():
                total += min(residual[col]*lo, residual[col]*hi)
            assert total > bound * scale
            print(m, l, kind, len(hist), total, "/", scale)
    assert not data


def exchange():
    """Projective frames via determinants and four-element subsets."""
    pts = [(x, y, 1) for x, y in product(range(5), repeat=2)] + [(1, y, 0) for y in range(5)] + [(0, 1, 0)]
    frame = {pts.index(p) for p in ((0, 0, 1), (1, 0, 0), (0, 1, 0), (1, 1, 1))}
    triples = set()
    for i, j, k in combinations(range(31), 3):
        (a, b, c), (d, e, f), (g, h, r) = pts[i], pts[j], pts[k]
        if (a*(e*r-f*h) + b*(f*g-d*r) + c*(d*h-e*g)) % 5 == 0:
            triples.add((i, j, k))
    assert len(triples) == 31*comb(6, 3)
    caps = set()
    bad = set()
    for four in combinations(range(31), 4):
        count = sum(t in triples for t in combinations(four, 3))
        if count == 4:
            bad.add(four)
        if count == 0:
            caps.add(four)
    valid, edges = [], []
    for rest in combinations(set(range(31))-frame, 4):
        points = sorted(frame | set(rest))
        if any(t in bad for t in combinations(points, 4)):
            continue
        parts = [set(t) for t in combinations(points, 4) if t in caps and
                 tuple(p for p in points if p not in t) in caps]
        valid.append(len(parts)//2)
        edges.append(sum(len(s & t) == 3 for s, t in combinations(parts, 2))//2)
    assert (len(valid), min(valid), max(valid)) == (6690, 4, 19) and min(edges) > 0
    print(len(valid), "sets, unordered partitions", min(valid), max(valid), "minimum exchange edges", min(edges))


def partition_losses():
    # Each opposite pair represents equality of its two values. Count pairings
    # separately even when they give the same coefficient vector.
    expressions = Counter()
    for (a, b), (c, d) in combinations(combinations(range(7), 2), 2):
        if len({a, b, c, d}) < 4:
            continue
        for s, t in product(range(1, 5), repeat=2):
            v = [0]*7
            v[a], v[b], v[c], v[d] = s, 5-s, t, 5-t
            expressions[tuple(v)] += 1
    assert Counter(expressions.values()) == {1: 840, 2: 420}
    # With active rank six, expressions for the same label differ by multiples
    # of one zero-sum relation. Permute coordinates to sort its support.
    maxima = {}
    for w in (5, 6, 7):
        peak = 0
        for rel in combinations_with_replacement(range(1, 5), w):
            if sum(rel) % 5:
                continue
            row = rel + (0,)*(7-w)
            inverse = pow(row[0], -1, 5)
            classes = Counter()
            for v, count in expressions.items():
                if w == 5 and not any(v[5:]):
                    continue  # Inactive label in the span of a five-circuit.
                key = tuple((x - v[0]*inverse*y) % 5 for x, y in zip(v, row))
                classes[key] += count
            peak = max(peak, max(classes.values()))
        maxima[w] = peak
    assert maxima == {5: 4, 6: 6, 7: 4}
    rank5, rank6, rank7 = comb(7, 2)//3 * 2, max(maxima.values()), max(expressions.values())
    print("Rank-six loss per inactive label by relation weight", maxima)
    return {3: max(rank5, 8*rank6), 4: max(rank5, 3*rank6, 10*rank7)}


def small_counts():
    assert Q(5**4, 4)*Q(4, 5)**6*(1 - Q(24, 4**5)) == 40
    assert 21*(31 - 36 + 15 - 4) > 40*3
    assert all(3*(6*a-31) - 2*comb(a, 2) < 0 for a in range(7, 11))
    local_lb = Q(5**5, 4)*Q(4, 5)**9*(1 - Q(100, 4**5) - Q(524, 4**7))
    assert local_lb > 90 and 900 > 13*64
    # Enumerate unlabeled equality partitions by restricted growth strings.
    strings = [(0,)]
    for _ in range(6):
        strings = [s + (v,) for s in strings for v in range(min(5, max(s) + 2))]
    shapes = Counter(tuple(sorted(Counter(s).values())) for s in strings if max(s) == 4)
    assert shapes == {(1, 1, 1, 1, 3): 35, (1, 1, 1, 2, 2): 105}
    losses = partition_losses()
    assert losses == {3: 48, 4: 20}
    for u, top in ((3, 132), (4, 439)):
        minimum = min(prod(4-i for i in exps) for exps in product(range(4), repeat=u) if sum(exps) <= u+2)
        assert minimum//4 * (sum(shapes.values()) - losses[u]) > top
    assert ceil(Q(792, 4))*5 > comb(13, 4)
    assert ceil(Q(8344, 25*4))*10 > comb(15, 3)
    assert ceil(Q(1062396, 3041*4)) > 19*(18*(17//3)//4)//5
    print("Nine-label local lower bound", local_lb, "partition shapes", shapes)


if __name__ == "__main__":
    ordinary()
    split()
    exchange()
    small_counts()
