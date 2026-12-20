"""Integral pieces of the group construction, with an actual order-88 lift."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random


def perfect(adjacency):
    """One matching of a square regular bipartite multigraph."""
    n = len(adjacency)
    owner = [-1] * n

    def visit(u, seen):
        for v in adjacency[u]:
            if owner[v] == -1:
                owner[v] = u
                return True
        for v in adjacency[u]:
            if v not in seen:
                seen.add(v)
                if visit(owner[v], seen):
                    owner[v] = u
                    return True
        return False

    for u in range(n):
        assert visit(u, set())
    inv = [-1] * n
    for v, u in enumerate(owner):
        inv[u] = v
    assert sorted(inv) == list(range(n))
    for u, v in enumerate(inv):
        adjacency[u][v] -= 1
        if not adjacency[u][v]:
            del adjacency[u][v]
    return inv


def tables(w, sizes):
    """Rows are permutations, and every class of columns is centered."""
    assert w % 2 == 1 and sum(sizes) == w
    k = (w - 1) // 12
    triples = [(-1, 0, 1)]
    for i in range(1, k + 1):
        g = (k+i, 3*k+i, -4*k-2*i)
        triples.extend([g, tuple(-v for v in g)])
    occupied = {abs(v) for g in triples for v in g}
    pairs = [(-v, v) for v in range(1, w//2+1) if v not in occupied]
    assert all(sum(g) == 0 for g in pairs + triples)
    assert sorted(v for g in pairs+triples for v in g) == list(range(-(w//2), w//2+1))
    # Compute all row counts, including the integral cyclic increments.
    T, P = len(triples), len(pairs)
    y = [[] for _ in range(w)]
    x = [[] for _ in range(w)]
    start = 0
    for r in sizes:
        low = (T*r)//w
        low -= (low-r) % 2
        count = (T*r-w*low)//2
        for u in range(w):
            a = low + 2*((u-start) % w < count)
            b = (r-3*a)//2
            assert a >= 0 and b >= 0 and 3*a+2*b == r
            y[u].append(a)
            x[u].append(b)
        start += count
    assert start % w == 0
    assigned = [[[] for _ in range(w)] for _ in sizes]
    classes = [j for j, r in enumerate(sizes) for _ in range(r)]
    for packets, need in ((pairs, x), (triples, y)):
        d = len(packets)
        if not d:
            continue
        assert all(sum(row) == d for row in need)
        graph = [Counter() for _ in range(w)]
        right = 0
        for j, r in enumerate(sizes):
            z = 0
            for u in range(w):
                for _ in range(need[u][j]):
                    graph[u][right+z//d] += 1
                    z += 1
            assert z == d*r
            right += r
        for packet in packets:
            for u, v in enumerate(perfect(graph)):
                assigned[classes[v]][u].extend(packet)
        assert not any(graph)
    cols = []
    for j, size in enumerate(sizes):
        graph = []
        for row in assigned[j]:
            assert len(set(row)) == len(row) == size and sum(row) == 0
            graph.append(Counter(x + w//2 for x in row))
        group = [perfect(graph) for _ in range(size)]
        assert not any(graph)
        assert all(sum(row) == size*(w//2) for row in zip(*group))
        cols += group
    assert all(sorted(row) == list(range(w)) for row in zip(*cols))
    return cols


def lift88():
    # Each edge gives both ordered patterns. These small class sizes were
    # chosen by integral enumeration. The sufficient cutoff 100 is not used.
    widths = [15, 15, 9, 15, 19, 15]
    edges = [(0,1,5), (0,3,10), (1,3,5), (1,5,5), (2,4,9), (4,5,10)]
    pats = {(a,b): r for i,j,r in edges for a,b in ((i,j),(j,i))}
    centers = [sum(widths[:i])+w//2 for i,w in enumerate(widths)]
    d = sum(r*abs(centers[i]-centers[j]) for (i,j),r in pats.items())
    assert d in [2610,2612]
    m = min(widths)
    n = sum(widths)
    rows = [[] for _ in range(2*m)]
    cache = {}
    for i, l in product(range(2), range(len(widths))):
        sizes = [r for p,r in pats.items() if p[i] == l]
        assert sum(sizes) == widths[l]
        cache[i,l] = iter(tables(widths[l],sizes))
    for p,r in pats.items():
        for _ in range(r):
            for i,l in enumerate(p):
                col = next(cache[i,l])
                for u,v in enumerate(col[:m]):
                    rows[i*m+u].append(sum(widths[:l])+v)
    assert len(rows[0]) == n
    # Latin completion uses symbols on the left and unused ranks on the right.
    full = list(range(n))
    missing = [Counter(set(full) - set(col)) for col in zip(*rows)]
    for _ in range(n-len(rows)):
        rows.append(perfect(missing))
    assert not any(missing)
    # Invert to get the requested square, then recover positions independently.
    square = [[row.index(c) for c in full] for row in rows]
    assert all(sorted(row) == full for row in square)
    assert all(sorted(col) == full for col in zip(*square))
    positions = [[row.index(s) for s in full] for row in square]
    assert rows == positions
    distance = lambda i,j: sum(abs(a-b) for a,b in zip(positions[i],positions[j]))
    assert {distance(i,j) for i in range(m) for j in range(m,2*m)} == {d}
    assert all(distance(i,j) <= n*(max(widths)-1)
               for i,j in combinations(range(m),2))
    hist = Counter(distance(i,j) for i,j in combinations(full,2))
    assert sum(hist.values()) == n*(n-1)//2
    assert sum(x*c for x,c in hist.items()) == n*n*(n*n-1)//6
    assert set(hist) - {2610,2612}
    print(f"order {n} completed and inverted, all {m*m} prescribed pairs have D = {d}")


def matchings(items):
    if not items:
        yield {}
    else:
        i, *tail = items
        for j in tail:
            for m in matchings([v for v in tail if v != j]):
                yield m | {i:j, j:i}


def signs():
    # Test the exact averaging operator on a family of row-sum-zero matrices.
    total = 0
    for t in (4,6,8,10):
        ms = list(matchings(list(range(t))))
        for l in range(2,t):
            for k in range(l+1,t):
                i,j = 0,1
                mat = [[0]*t for _ in range(t)]
                for a,b,v in ((i,j,1),(j,k,-1),(k,l,1),(l,i,-1)):
                    mat[a][b] = mat[b][a] = v
                for a,b in combinations(range(t),2):
                    s = sum(mat[a][b]-mat[a][m[b]]-mat[m[a]][b]+mat[m[a]][m[b]]
                            for m in ms if m[a] != b)
                    assert s*(t-3) == mat[a][b]*(t-2)*len(ms)
                    total += 1
    print(f"{total} correlation entries checked by exact matching averages")


def changes():
    # Recompute every pair distance and every margin, ignoring the formulas.
    count = 0
    t = 4
    for x,y,z,v in combinations(range(8),4):
        ks = [i for i in range(8) if i not in (x,y,z,v)][:t-2]
        for p in permutations(range(t)):
            pats = [tuple(([a,b]+ks)[u] for u in p)
                    for a,b in ((x,y),(z,v),(x,v),(z,y))]
            for col in zip(*pats):
                assert sorted(col[:2]) == sorted(col[2:])
            for i,j in combinations(range(t),2):
                d = [abs(f[i]**2-f[j]**2) for f in pats]
                assert sum(d[2:])-sum(d[:2]) == (2*(z*z-y*y) if {p[i],p[j]} == {0,1} else 0)
            count += 1
    print(f"{count} isolated two-group corrections checked")


def widths():
    rng = Random(260308322)
    tests = 0
    C = 10**6
    for t in (608, 2100, 19840):
        for extra in (2, 3):
            b = t+extra
            for n in (C*b*b+b % 2, C*(b+2)**2-2+b % 2,
                      C*b*b+2*rng.randrange(C*(2*b+2))+b % 2):
                assert C*b**2 <= n < C*(b+2)**2
                w = n//b | 1
                size = b//30
                pinned = [w]*size+[w+2]*size+[w+2*(i % 2) for i in range(size)]
                other = b-len(pinned)
                v = (n-sum(pinned))//other
                v -= 1-v % 2
                up = (n-sum(pinned)-other*v)//2
                free = [v+2]*up + [v]*(other-up)
                start = b//3
                widths = free[:start] + pinned + free[start:]
                assert b//4 <= start and start+len(pinned) <= 3*b//4
                assert len(widths) == b and sum(widths) == n
                assert all(x % 2 and abs(b*x-n) <= 5*b and n-t*x > 0 for x in widths)
                assert sum(n-t*x for x in widths) == extra*n
                assert 0 < n-t*min(widths) <= extra*max(widths)+5*b
                centers = [widths[0]//2]
                for u, z in zip(widths, widths[1:]):
                    centers.append(centers[-1]+(u+z)//2)
                step = 1
                slopes = []
                while step <= b//300:
                    blocks = b//(100*step)
                    assert 2*step*blocks <= size
                    for k in range(blocks*step):
                        a = start+2*step*(k//step)+k % step
                        x = centers[a+step]-centers[a]
                        y = centers[a+size+step]-centers[a+size]
                        assert (x, y-x) == (w*step, 2*step)
                        if step == 1:
                            assert centers[a+2*size+1]-centers[a+2*size]-x == 1
                        tests += 1
                    slopes += [w*step, 2*step]
                    step *= 2
                assert len(set(slopes+[1])) == len(slopes)+1
    print(f"18 odd slot lists, exact margins and {tests} dyadic center pairs checked")


if __name__ == "__main__":
    signs()
    changes()
    widths()
    lift88()
    for sizes in ([100,101],[101,103,105],[117,125,111,142]):
        tables(sum(sizes),sizes)
        print(f"centered classes {sizes} verified on all rows and columns")
