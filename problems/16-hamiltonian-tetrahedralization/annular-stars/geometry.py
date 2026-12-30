"""Rational examples. The output is a certificate in homogeneous coordinates."""
from collections import defaultdict
from fractions import Fraction as Rat
from itertools import combinations
from math import gcd, lcm

from states import node, obstruction

if not __debug__:
    raise SystemExit("Run without Python optimization")


def edge(a, b):
    return (a, b) if a < b else (b, a)


def tri(a, b, c):
    return tuple(sorted((a, b, c)))


def cyc(L):
    return zip(L, L[1:] + L[:1])


def adjacency(triangles):
    A = defaultdict(list)
    for t in sorted(triangles):
        for e in combinations(t, 2):
            A[e].append(t)
    return dict(A)


def fan(L, r):
    return {tri(r, a, b) for a, b in cyc(L) if r not in (a, b)}


def homogeneous(v):
    d = lcm(*(t.denominator for t in v))
    return tuple(int(t*d) for t in v) + (d,)


def determinant(a, b, c):
    return (a[0]*(b[1]*c[-1]-b[-1]*c[1])
            + a[1]*(b[-1]*c[0]-b[0]*c[-1])
            + a[-1]*(b[0]*c[1]-b[1]*c[0]))


def signed(q, i, j, k):
    return determinant(q[i], q[j], q[k])


def inside(q, x, a, b, c):
    w = signed(q, a, b, c)
    return all(w*signed(q, i, j, x) > 0 for i, j in cyc([a, b, c]))


def split_branches(D, F):
    links = adjacency(D)
    out = {}
    def walk(a, b, t, side, depth):
        for t1 in links[edge(a, b)]:
            if t1 == t:
                continue
            x, = set(t1)-{a, b}
            assert x not in out
            out[x] = (a, b, side, depth)
            walk(a, x, t1, side, depth+1)
            walk(x, b, t1, side, depth+1)
    for s, (a, b) in enumerate(cyc(list(F))):
        walk(a, b, F, s, 1)
    return out


def barycentric(s, t, side):
    w = [1-s-t, s, t]
    shifted = [w[(j-side) % 3] for j in range(3)]
    return shifted[1], shifted[2]


def grid(D, F, widths, peak):
    """The strip construction in the text. Indices in U and V increase together."""
    m, n = len(widths), sum(widths)
    assert all(k >= 0 for k in widths) and all(widths[c] == 1 for c in F)
    U, V = list(range(m)), list(range(m, m+n))
    parents = split_branches(D, F)
    assert len(parents) == m-3
    H = max([d for a, b, side, d in parents.values()] + [0])
    h = Rat(1, 100*m)
    t = Rat(1, 10000*m**2)
    eps = Rat(1, 10000*m**2)**3
    q = {}
    tip = []
    for i, k in enumerate(widths):
        tip.append(m+sum(widths[:i+1])-1)
    for side, (a, b) in enumerate(cyc(list(F))):
        length = (b-a) % m
        for f in range(length):
            i = (a+f) % m
            x = Rat(f, length)
            delta = 0
            if f:
                _, _, s, d = parents[i]
                assert s == side
                delta = eps**(H+1-d)
            q[i] = homogeneous((*barycentric(x, delta, side), t*x*(1-x)))
            k = widths[i]
            for j in range(1, k+1):
                v = tip[i]+j-k
                span = 1
                while widths[(i+span) % m] == 0:
                    span += 1
                offset = Rat(span, 2) if j == k else Rat(2*j-k, 8*k)
                r = (f+offset)/length
                depth = h*(1-t*r*(1-r))
                height = 1 + (t*t if v == peak else 0)
                q[v] = homogeneous((*barycentric(r, depth, side), height))
    assert sorted(q) == U+V
    # Projection from (0,0,-2) onto the plane z=0.
    points = []
    for i in U+V:
        a, b, c, d = q[i]
        w = (2*a, 2*b, 2*c, 2*d-c)
        g = gcd(*w)
        points.append(tuple(t//g for t in w))
    points.append((0, 0, -2, 1))
    return q, points, parents, U, V, tip


def comparison(k):
    """The k repeated blocks with two additional consecutive leaves."""
    assert k >= 1
    A = obstruction()
    for _ in range(k-1):
        A = node(A, obstruction())
    A = node(A, node(None, None))
    D = set()
    widths = [2, 1]  # the fan center is in the gap at 0
    def draw(tree, a):
        if tree is None:
            return a+1
        left, h, right = tree
        b = draw(left, a)
        assert b == len(widths)
        widths.append(h)
        c = draw(right, b)
        D.add(tri(a, b, c))
        return c
    c = draw(A, 1)
    widths.append(1)
    D.add(tri(0, 1, c))
    assert (len(widths), sum(widths)) == (36*k+4, 48*k+5)
    return D, tri(c-2, c-1, c), widths, len(widths), False


def string(length, flat=True):
    assert length >= 2
    # The letters on the three sides are 0,2,4. The long list is at 1.
    D = {(0, 2, 4), (0, 1, 2), (2, 3, 4), (0, 4, 5)}
    widths = [1, length, 1, 1, 1, 1]
    return D, (0, 2, 4), widths, 6+length+3, flat


def second_star():
    D = {(0, 1, 3), (1, 2, 3), (0, 3, 4)}
    return D, (0, 1, 3), [1]*5, 8, False


def sphere(data):
    D, F, widths, center, flat = data
    q, points, parents, U, V, tip = grid(D, F, widths, None if flat else center)
    E = fan(V, center)
    P = {tri(u, (u+1) % len(U), tip[u]) for u in U}
    lists = {u: [V[(tip[u]-len(U)-widths[u]+i) % len(V)]
                 for i in range(widths[u]+1)] for u in U}
    Q = {tri(u, a, b) for u, L in lists.items() for a, b in zip(L, L[1:])}
    T = D | E | P | Q
    assert len(T) == 2*(len(U)+len(V))-4
    Tadj = adjacency(T)
    assert all(len(L) == 2 for L in Tadj.values())
    for i, j, l in zip(V, V[1:]+V[:1], V[2:]+V[:2]):
        assert signed(q, i, j, l) > 0
    for u, (a, b, _, _) in parents.items():
        for e in Tadj:
            if u in e:
                z, = set(e)-{u}
                if z not in (a, b):
                    assert inside(q, u, a, b, z)
    return dict(D=D, E=E, F=F, P=P, Q=Q, T=T, adj=Tadj, q=q, points=points,
                U=U, V=V, center=center, flat=flat, lists=lists, parents=parents)
