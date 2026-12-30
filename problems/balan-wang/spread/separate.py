"""Find unequal maximal minors and a weak measurement block using exact integers.

The input is an object with an integer 'rows' array. By default each row is
independently normalized. The row order determines all tie breaks. Full spark
is a hypothesis for the asymptotic guarantee, not a fact checked here.
The companion proof.py reads the witness without replaying the search.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from storage import publish
from math import comb, factorial, gcd, isqrt, lcm
from pathlib import Path


def check(test, message):
    if not test:
        raise ValueError(message)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def input_rows(data):
    a = data.get('rows') if type(data) is dict else None
    check(type(a) is list and len(a) >= 3 and type(a[0]) is list, 'rows')
    m = len(a[0])
    check(2 <= m < len(a), 'need n > m >= 2')
    for row in a:
        check(type(row) is list and len(row) == m
              and all(type(x) is int for x in row) and any(row),
              'expected nonzero integer rows of equal length')
    return a


def fingerprint(a):
    return hashlib.sha256(json.dumps(a, separators=(',', ':')).encode()).hexdigest()


def scales(a, mode):
    if mode == 'unit':
        lengths = [dot(row, row) for row in a]
        common = lcm(*lengths)
        return [common//v for v in lengths]
    check(mode == 'raw', 'unknown scaling')
    return [1]*len(a)


def gram(a, w):
    columns = list(zip(*a))
    return [[dot(c, [x*t for x, t in zip(d, w)]) for d in columns]
            for c in columns]


def divide(x, d):
    q, r = divmod(x, d)
    check(not r, 'inexact determinant division')
    return q


def adjugate(a):
    """Positive definite integer matrix. Fraction-free Gauss-Jordan."""
    m = len(a)
    work = [row[:] + [int(i == j) for j in range(m)] for i, row in enumerate(a)]
    den = 1
    for j in range(m):
        pivot = work[j]
        p = pivot[j]
        check(p > 0, 'singular Gram matrix')
        for i, row in enumerate(work):
            if i != j:
                t = row[j]
                work[i] = [divide(p*x - t*y, den) for x, y in zip(row, pivot)]
        den = p
    return den, [row[m:] for row in work]


@dataclass(frozen=True)
class Node:
    labels: tuple
    h: int
    mass: int
    mat: list
    # mat / mass is similar, by diagonal scaling, to the projection.
    # Its diagonal and the products of transposed entries are unchanged.

    def child(self, i, take):
        r = self.mat
        keep = [j for j in range(len(r)) if j != i]
        new = r[i][i] if take else self.mass - r[i][i]
        check(new > 0, 'zero conditional weight, check full spark')
        sign = -1 if take else 1
        a = [[divide(new*r[j][k] + sign*r[j][i]*r[i][k], self.mass)
              for k in keep] for j in keep]
        return Node(self.labels[:i] + self.labels[i+1:], self.h-int(take), new, a)

    def excess(self):
        n = len(self.labels)
        return Fraction(sum(abs(n*row[i] - self.h*self.mass)
                            for i, row in enumerate(self.mat)), n*n*self.mass)

    def positive(self):
        n = len(self.labels)
        return tuple(j for i, j in enumerate(self.labels)
                     if n*self.mat[i][i] > self.h*self.mass)

    def terms(self, scale, precision, last=False):
        """Round each contribution to within 1/precision on an integer grid."""
        n, h, d, r = len(self.labels), self.h, self.mass, self.mat
        v = n*d
        score = 0
        for i, row in enumerate(r):
            x = scale*abs(n*row[i] - h*d)
            score += x*x if x <= v else (2*x-v)*v
        first = (precision*score)//(2*n*v*v)
        if last:
            return first, 0
        norm = h*(n-h)*d*d
        factor = (n-1)*n*n
        second = 0
        for i in range(n):
            for j in range(i):
                u = factor*r[i][j]*r[j][i]
                # H(u) = (1 - 2u/(u+norm))**2. Avoid squaring long denominators.
                half = 4*precision
                z = half - (2*half*u // (u+norm))
                second += z*z
        return first, Fraction(second, 16*precision*comb(n, 2))


def content(w, m):
    """Common divisor of products of weights over m distinct labels."""
    g = [1]+[0]*m
    for v in w:
        for k in range(m, 0, -1):
            g[k] = gcd(g[k], v*g[k-1])
    return g[m]


def root(a, w, divisor=None):
    if divisor is None:
        divisor = content(w, len(a[0]))
    n = len(a)
    d, adj = adjugate(gram(a, w))
    proj = []
    for row in a:
        v = [dot(row, col) for col in adj]
        proj.append([divide(dot(v, other)*weight, divisor) for other, weight in zip(a, w)])
    return Node(tuple(range(n)), len(a[0]), divide(d, divisor), proj)


def find_node(start):
    """Maximize the potential over children for each dyadic coefficient."""
    n, m = len(start.labels), start.h
    steps = min(m, n-m)//2
    best, best_path, largest = start, (), start.excess()
    scale = isqrt(n-1)+1
    # Walk shared prefixes only once, including when all paths coincide.
    paths = [(start, (), range((n-1).bit_length()+1))]
    for t in range(1, steps+1):
        following = []
        for parent, path, powers in paths:
            choices = {}
            for i, label in enumerate(parent.labels):
                for take in (0, 1):
                    child = parent.child(i, take)
                    u, v = child.terms(scale, n**4, t == steps)
                    for power in powers:
                        score = (steps << power)*u + (steps-t)*v
                        if power not in choices or score > choices[power][0]:
                            choices[power] = (score, (label, take), child)
            groups = {}
            for power, (_, move, child) in choices.items():
                if move not in groups:
                    groups[move] = (child, path+(move,), [])
                groups[move][2].append(power)
            for child, walk, _ in groups.values():
                dev = child.excess()
                if dev > largest:
                    best, best_path, largest = child, walk, dev
            following.extend(groups.values())
        paths = following
    return best, best_path


def interpolation(h):
    """Row k extracts h! times the kth coefficient from values at 1,...,h+1."""
    out = []
    for j in range(h+1):
        poly = [(-1)**(h-j)*comb(h, j)]
        for i in range(h+1):
            if i == j:
                continue
            poly = [u-(i+1)*v for u, v in zip([0]+poly, poly+[0])]
        out.append(poly)
    return list(zip(*out))


def layers(a, w, path, selected):
    current = []
    h = len(a[0]) - sum(t for _, t in path)
    divisor = content(w, len(a[0]))
    for t in range(1, h+2):
        state = root(a, [v*t if i in selected else v for i, v in enumerate(w)], divisor)
        for j, take in path:
            state = state.child(state.labels.index(j), take)
        current.append(state)
    return current


def size(n, h, count, k):
    if not (0 <= k <= count and 0 <= h-k <= n-count):
        return 0
    return comb(count, k)*comb(n-count, h-k)


def round_layer(states, selected, path, k, row, upper):
    """Greedy conditional expectation with the original total count k fixed."""
    base = [j for j, take in path if take]
    left = k
    count = len(selected)
    node = states[0]
    while 0 < node.h < len(node.labels):
        n, h = len(node.labels), node.h
        label = node.labels[0]
        marked = int(label in selected)
        count -= marked
        yes = size(n-1, h-1, count, left-marked)
        no = size(n-1, h, count, left)
        check(yes or no, 'infeasible layer')
        if not yes or not no:
            take = bool(yes)
        else:
            included = dot(row, [s.mat[0][0] for s in states])
            total = dot(row, [s.mass for s in states])
            check(0 < included < total, 'missing completions')
            gap = included*(yes+no) - total*yes
            take = (gap >= 0) if upper else (gap <= 0)
        if take:
            left -= marked
            base.append(label)
        states = [s.child(0, take) for s in states]
        node = states[0]
    if node.h:
        base += list(node.labels)
    return sorted(base)


def separate(a, w):
    node, path = find_node(root(a, w))
    marked = node.positive()
    states = layers(a, w, path, marked)
    coeff = interpolation(node.h)
    by_k = {}
    for k, row in enumerate(coeff):
        number = size(len(node.labels), node.h, len(marked), k)
        if number:
            total = dot(row, [v.mass for v in states])
            check(total > 0, 'zero mass layer')
            by_k[k] = Fraction(total, number*factorial(node.h))
    high, low = max(by_k, key=by_k.get), min(by_k, key=by_k.get)
    large = round_layer(states, marked, path, high, coeff[high], True)
    small = round_layer(states, marked, path, low, coeff[low], False)
    return large, small, path, marked, (high, low), by_k


def block(a, w, ids):
    sub = [a[i] for i in ids]
    return gram(sub, [w[i] for i in ids])


def neighbors(a, w, ids):
    """Return the smallest and largest squared one-exchange factors."""
    det, adj = adjugate(block(a, w, ids))
    options = []
    for i, row in enumerate(a):
        if i not in ids:
            x = [dot(row, r) for r in adj]
            for j in ids:
                factor = w[i]*w[j]*dot(x, a[j])**2
                options.append((factor, j, i))
    check(min(options)[0] > 0, 'singular neighboring block')
    result = []
    for factor, old, new in (min(options), max(options)):
        result.append((Fraction(factor, det*det), sorted((set(ids)-{old}) | {new})))
    return result


def improve(a, w, high, low, moves):
    """A bounded additional search. Its results are always rechecked separately."""
    best = (Fraction(), None, None)
    endpoints = []
    for ids, upward in [(high, True), (low, False)]:
        for step in range(moves+1):
            (u, smaller), (v, larger) = neighbors(a, w, ids)
            if v > best[0]:
                best = (v, larger, ids)
            if 1/u > best[0]:
                best = (1/u, ids, smaller)
            if step == moves or (v <= 1 if upward else u >= 1):
                break
            ids = larger if upward else smaller
        endpoints.append(ids)
    return endpoints, list(best[1:])


def primitive(x):
    g = gcd(*x)
    check(g != 0, 'zero vector')
    return [v//g for v in x]


def rayleigh(a, w, ids):
    """Integer inverse iteration. Returns a direction, not a lower bound."""
    g = block(a, w, ids)
    _, adj = adjugate(g)
    x = primitive(max(adj, key=lambda u: dot(u, u)))
    for _ in range(4):
        x = primitive([dot(u, x) for u in adj])
    q = Fraction(sum(v*dot(row, x) for v, row in zip(x, g)), dot(x, x))
    # Compact the test direction if its quotient barely changes.
    bits = 32
    mx = max(map(abs, x))
    while bits < mx.bit_length():
        y = primitive([(v*(1 << bits)+mx//2)//mx for v in x])
        u = Fraction(sum(v*dot(row, y) for v, row in zip(y, g)), dot(y, y))
        if 10**15*u <= (10**15+1)*q:
            return u, ids, y
        bits *= 2
    return q, ids, x


def partner(a, ids, x):
    """Construct y with Ay zero outside the block and |Ay| >= |Ax| on it."""
    i0 = ids[0]
    rows = [a[i] for i in range(len(a)) if i not in ids] + [a[i0]]
    _, adj = adjugate(gram(rows, [1]*len(rows)))
    y = primitive([dot(col, a[i0]) for col in adj])
    # The final multiplier is unnecessary in the certificate. The verifier
    # reconstructs it from x and the primitive y.
    check(all(dot(a[i], y) != 0 for i in ids), 'non-generic complement')
    return y


def solve(a, mode='unit', moves=2):
    n, m = len(a), len(a[0])
    w = scales(a, mode)
    high, low, *_ = separate(a, w)
    extremes, edge = improve(a, w, high, low, moves)
    _, bad, x = min(rayleigh(a, w, ids) for ids in (low, extremes[1], edge[1]))
    ans = {
        'format': 'minor-gap-1', 'rows_sha256': fingerprint(a), 'scale': mode,
        'rounded': [high, low], 'extremes': extremes, 'exchange': edge,
        'block': bad, 'test': [hex(v) for v in x],
    }
    if n == 2*m-1:
        ans['partner'] = [hex(v) for v in partner(a, bad, x)]
    return ans


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source', type=Path, help='integer directions in JSON')
    ap.add_argument('output', type=Path, help='new certificate name')
    ap.add_argument('--scale', choices=['unit', 'raw'], default='unit')
    ap.add_argument('--moves', type=int, default=2, help='extra swaps per end')
    opt = ap.parse_args()
    check(opt.moves >= 0, 'negative move count')
    a = input_rows(json.loads(opt.source.read_text()))
    ans = solve(a, opt.scale, opt.moves)
    text = json.dumps(ans, sort_keys=True, indent=2)+'\n'
    if opt.output.exists():
        check(opt.output.read_text() == text, 'output already exists with other content')
        print('unchanged', opt.output)
    else:
        publish(opt.output, text)
        print('wrote', opt.output)


if __name__ == '__main__':
    main()
