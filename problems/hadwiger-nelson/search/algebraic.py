"""An exact, exhaustive hierarchy of joint six-label tests.

Coefficients are listed in ascending degree. Under evaluation at any real
root of P in (0,1), the output graph maps to the plane's unit graph. We
retain only certified directions, so this may be a proper subgraph.
"""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import product
from math import gcd
import json


def require(test, message):
    if not test:
        raise ValueError(message)


def square_key(a, poly):
    """Return lc(P)^(d-1) times the remainder of a^2 in Q[t]/P."""
    d = len(poly)-1
    c = [0]*(2*d-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(a):
                c[i+j] += x*y
    # Scale also when the high coefficient vanishes. Every key has the
    # same denominator, so opposite squares can be matched by integers.
    for i in range(2*d-2, d-1, -1):
        top = c.pop()
        c = [v*poly[-1] for v in c]
        for j in range(d):
            c[i-d+j] -= top*poly[j]
    return tuple(c)


def directions(poly, denominator, height, split=False):
    """Meet the two squares in the middle. Split restricts the two supports."""
    d = len(poly)-1
    require(d >= 1 and poly[-1] and poly[0]*sum(poly) < 0, "need a strict sign change")
    require(denominator > 0 and height > 0, "invalid coefficient bounds")
    target = (denominator**2 * poly[-1]**(d-1),)+(0,)*(d-1)

    def squares(parity):
        values = range(-height, height+1)
        buckets = defaultdict(list)
        for v in product(*(values if not split or i%2 == parity else (0,) for i in range(d))):
            buckets[square_key(v,poly)].append(v)
        return buckets
    left = squares(1)
    right = squares(0) if split else left
    out = []
    for q, xs in left.items():
        ys = right.get(tuple(a-b for a,b in zip(target,q)), ())
        out.extend(x+y for x in xs for y in ys)
    return sorted(out)


def ball(d, vectors, radius):
    """Duplicate sums are identified in coefficient space, before evaluation."""
    require(radius >= 0, "negative radius")
    origin = (0,)*(2*d)
    seen = {origin}
    layer = {origin}
    sizes = [1]
    for _ in range(radius):
        nxt = {tuple(a+b for a,b in zip(p,v)) for p in layer for v in vectors}
        layer = nxt-seen
        seen.update(layer)
        sizes.append(len(seen))
    points = sorted(seen)
    index = {p:i for i,p in enumerate(points)}
    adj = [set() for _ in points]
    for i, p in enumerate(points):
        for v in vectors:
            j = index.get(tuple(a+b for a,b in zip(p,v)))
            if j is not None:
                adj[i].add(j)
    require(all(i != j and i in adj[j] for i,A in enumerate(adj) for j in A),
            "asymmetric edge or loop")
    return sizes, points, adj


def colour(adj, k):
    """Complete backtracking, choosing the most colour-constrained point next."""
    require(k > 0, "need at least one label")
    labels = [-1]*len(adj)
    free = set(range(len(adj)))
    stack = []
    def choices(i):
        ban = {labels[j] for j in adj[i] if labels[j] >= 0}
        return tuple(a for a in range(k) if a not in ban)
    while free:
        v = min(free, key=lambda i: (len(choices(i)), -len(adj[i]), i))
        # With colours introduced in order, at most one unused choice is needed.
        allowed = tuple(a for a in choices(v) if a <= max(labels)+1)
        while not allowed:
            if not stack:
                return None
            v, allowed = stack.pop()
            labels[v] = -1
            free.add(v)
        labels[v] = allowed[0]
        free.remove(v)
        stack.append((v, allowed[1:]))
    require(all(0 <= x < k for x in labels) and
            all(labels[i] != labels[j] for i,A in enumerate(adj) for j in A),
            "invalid assignment")
    return labels


def trial(p, D, h, depth, k, split=False):
    vs = directions(p, D, h, split)
    sizes, points, adj = ball(len(p)-1, vs, depth)
    answer = colour(adj, k)
    summary = dict(polynomial=list(p), denominator=D, height=h, radius=depth, split=split,
                   directions=len(vs), sizes=sizes, edges=sum(map(len,adj))//2,
                   labels=k, colourable=answer is not None)
    return summary, points, adj, answer


def levels(through, k):
    """Finite prefixes of a fair enumeration. No restrictions on supports."""
    for h in range(1, through+1):
        for d in range(1, h+1):
            for p in product(range(-h,h+1), repeat=d+1):
                if p[-1] <= 0 or p[0]*sum(p) >= 0 or gcd(*p) != 1:
                    continue
                for D in range(1, h+1):
                    yield trial(p, D, h, h, k)


def main():
    a = ArgumentParser(description=__doc__)
    mode = a.add_mutually_exclusive_group(required=True)
    mode.add_argument('--through', type=int, help='test every stage through this positive integer')
    mode.add_argument('--polynomial', nargs='+', type=int, help='coefficients from constant to leading term')
    a.add_argument('--denominator', type=int, default=1)
    a.add_argument('--height', type=int, default=1)
    a.add_argument('--radius', type=int, default=2)
    a.add_argument('--colours', type=int, default=6)
    a.add_argument('--split', action='store_true', help='x uses odd powers, y uses even powers')
    a.add_argument('--data', action='store_true', help='include coefficients, edges and any colouring')
    args = a.parse_args()
    if args.through is not None:
        if args.through < 1 or args.split:
            a.error('use positive levels and unrestricted supports for the exhaustive search')
        cases = levels(args.through, args.colours)
    else:
        cases = [trial(args.polynomial, args.denominator, args.height, args.radius, args.colours, args.split)]
    for row, points, adj, c in cases:
        if args.data or c is None:
            row.update(points=points, pairs=[(i,j) for i,A in enumerate(adj) for j in sorted(A) if i<j],
                       assignment=c)
        print(json.dumps(row,separators=(',',':')),flush=True)
        if c is None:
            break


if __name__ == '__main__':
    main()
