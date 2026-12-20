"""Integer tests for the projective incidence and balanced ternary obstruction."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product

from structure import imbalance, witnesses


def unit(k, i):
    return tuple(int(i == j) for j in range(1, k+1))


def depth(v):
    return max((i for i, t in enumerate(v, 1) if t), default=0)


def negate(v):
    return tuple(-x for x in v)


def point(v):
    i = depth(v)
    assert i
    return v if v[i-1] == 1 else negate(v)


def join(v, u, sign=1):
    return point(tuple((x+sign*y+1) % 3-1 for x, y in zip(v, u)))


def edge(u, v):
    return tuple(sorted((u, v)))


def points(k):
    for i in range(1, k+1):
        for p in product((0, 1, -1), repeat=i-1):
            yield p+(1,)+(0,)*(k-i)


def gram(k, vertices):
    # Coordinates of 3^(k-2) Z, transposed. Store only the nonzero overlaps.
    entries = defaultdict(list)
    for u in vertices:
        i = depth(u)
        x = 3**(k-i)
        prefix = u[:i-1]+(0,)*(k-i+1)
        entries[u].append((u, x))
        if any(prefix):
            v = point(prefix)
            entries[v].append((u, 2*x if prefix == v else -2*x))
        for j in range(i+1, k+1):
            for t in (u, negate(u)):
                v = t[:j-1]+(1,)+(0,)*(k-j)
                entries[v].append((u, 2*3**(k-j)))
    g = Counter()
    for terms in entries.values():
        for (u, x), (v, y) in combinations(terms, 2):
            assert u != v
            g[edge(u, v)] += x*y
    return g


def check_transform(k, vertices, g):
    # Signed digits in order of the actual positive ranks. For the folded
    # measure the origin occurs once and each other rank occurs twice.
    q = 3**k
    ordered = list(product((-1, 0, 1), repeat=k))
    pref = {}
    for u in vertices:
        x = 2
        p = [x]
        for y in ordered[q//2+1:]:
            t = sum(a*b for a, b in zip(u, y)) % 3
            x += (-2 if t else 4)
            p.append(x)
        assert x == 0
        pref[u] = p
    for u, v in combinations(vertices, 2):
        assert 3*sum(x*y for x, y in zip(pref[u], pref[v])) == q*g[edge(u, v)]


def check_prices(k, vertices, g):
    # Scale the entries by 81*3^(2k-4), so all label prices are integral.
    A, D, B, C = vertices[:4]
    line = {A, B, C, D}
    factor = 3**(2*k-4)
    assert [g[edge(u, v)] for u, v in combinations((A, B, C, D), 2)] == [
        t*factor for t in (8, -4, 0, -4, 0, 0)]
    t = {j: 3**(k-j) for j in range(1, k+1)}
    for z in ([36, 108, 0] if k == 3 else [36, 108]):
        p = Counter({A: 108*factor, D: 12*factor if z else 0,
                     B: z*factor, C: z*factor})
        l = Counter({unit(k, 3): 36*factor,
                     join(unit(k, 2), unit(k, 3)): (108-z)*factor})
        if k >= 4:
            l[unit(k, 4)] = 4*factor
        for j in range(5, k+1):
            l[unit(k, j)] = 54*t[j]*3**(k-2)
        for j, i in combinations(range(3, k+1), 2):
            l[join(unit(k, j), unit(k, i))] = 324*t[j]*t[i]
            if j >= 4:
                l[join(unit(k, j), unit(k, i), -1)] = 324*t[j]*t[i]
        for (u, v), val in g.items():
            if val < 0 and not {u, v} <= line:
                cost = p[u]+p[v]+l[join(u, v)]+l[join(u, v, -1)]
                assert cost >= -81*val, (k, u, v, val, cost)
        price = {0: 288, 36: 275, 108: 131}[z]
        assert 2*sum(l.values()) <= price*factor
        for h in range(1, 5):
            for rest in combinations_with_replacement(combinations(line, 2), h-1):
                edges = ((A, B),)+rest
                count = Counter(v for e in edges for v in e)
                if any(count[v] > 2 or h-count[v] > 2 for v in line):
                    continue
                neg = sum(g[edge(u, v)] < 0 for u, v in edges)
                assert neg <= 1
                if (z == 0 and h != 1) or (z == 36 and neg) or (z == 108 and not neg):
                    continue
                net = 81*sum(g[edge(u, v)] for u, v in edges)
                net -= sum(p[u]*(2-count[u]) for u in line)+price*factor
                target = 252 if not z else 133 if not neg else -47 if h == 2 else 73
                assert net >= target*factor


def square(d, tail):
    # Repeatedly multiply by X with the stated monic relation of degree d.
    x = (0,)*(d-1)+(1,)
    powers = []
    for _ in range(3**d-1):
        powers.append(x)
        x = tuple((b+x[0]*a) % 3 for a, b in zip(tail, x[1:]+(0,)))
    assert x == powers[0] and len(set(powers)) == 3**d-1
    n = len(powers)//2
    p = [abs(sum(((t+1) % 3-1)*3**j for j, t in enumerate(reversed(x))))-1
         for x in powers[:n]]
    return [p[i:]+p[:i] for i in range(n)]


if __name__ == "__main__":
    data = witnesses()
    for d, poly in [(2, (1, 1)), (3, (0, 1, 2)), (4, (0, 0, 1, 1))]:
        T, good, _ = imbalance(square(d, poly))
        assert good == (d == 2)
        n = (3**d-1)//2
        assert d == 2 or 80000*T >= 3*(2*n+1)**3
        p = data[n]
        assert imbalance([p[i:]+p[:i] for i in range(n)])[1]
        print(f"n={n}, 3I={T}, ternary attainment {good}, archived attainment True")
    for d in range(2, 9):
        V = list(points(d))
        g = gram(d, V)
        if d <= 5:
            check_transform(d, V, g)
        if d >= 3:
            check_prices(d, V, g)
        print(f"d={d}, {len(V)} points, {len(g)} overlaps")
