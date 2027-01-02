"""Check the six sites and the two successive flips of the local example."""
from collections import Counter
from itertools import combinations, pairwise

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

X = dict(a=(4, 0, 0), b=(0, 4, 0), c=(0, 0, 4), d=(0, 0, 0),
         x=(3, -2, -1), y=(-2, 2, 2))
H, M, N, G = 'abcd', 'acdx', 'bcdy', 'abdx'
old = (H, M, N, G)
middle = ('abcy', 'abdy', 'acdy', M, G)
new = ('abcy', 'acxy', 'cdxy', 'adxy', 'abdy', G)


def det(t):
    a, b, c, d = [X[k] for k in t]
    (u, v, w), (i, j, k), (p, q, r) = [
        tuple(m-n for m, n in zip(point, a)) for point in (b, c, d)
    ]
    return u*(j*r-k*q) - v*(i*r-k*p) + w*(i*q-j*p)


def subsets(s, n):
    return (''.join(t) for t in combinations(sorted(s), n))


def compatible(a, b):
    covered = set()
    for f in subsets(set(a+b), 3):
        left = [det(f+i) for i in a]
        right = [det(f+i) for i in b]
        if max(left) <= 0 <= min(right) or max(right) <= 0 <= min(left):
            covered.update(k for k in a+b if det(f+k))
    return (set(a) ^ set(b)) <= covered


def weight(mesh):
    return sum(abs(det(t)) for t in mesh)


def exchanged(a, b):
    f = set(a) & set(b)
    assert len(f) == 3
    p, = set(a)-f
    q, = set(b)-f
    return {''.join(sorted((v, w, p, q))) for v, w in combinations(f, 2)}


def main():
    hull = set()
    for f in subsets(X, 3):
        values = [det(f+k) for k in X if k not in f]
        if min(values) >= 0 or max(values) <= 0:
            assert all(values)
            hull.add(f)
    assert hull == set('abc abx acx bcy bdy bdx cdx cdy'.split())
    assert set().union(*map(set, hull)) == set(X)
    assert sum(abs(det(f+'d')) for f in hull) == 144
    for mesh in (old, middle, new):
        counts = Counter(f for t in mesh for f in subsets(t, 3))
        assert set(counts.values()) == {1, 2}
        assert {f for f, n in counts.items() if n == 1} == hull
        assert all(det(t) for t in mesh) and weight(mesh) == 144
        assert all(compatible(a, b) for a, b in combinations(mesh, 2))
    for route in ((H, G), ('abcy', 'acdy', 'abdy', G), new):
        assert all(len(set(a) & set(b)) == 3 for a, b in pairwise(route))
        assert set('abc') <= set(route[0]) and set('abx') <= set(route[-1])
    for a, b, scores in [(M, H, (96, 128)), (M, G, (48, 176)),
                         (N, H, (96, 96)), (M, 'acdy', (64, 64))]:
        assert (weight([a, b]), weight(exchanged(a, b))) == scores
        print(a, b, *scores)
    assert (set(old) - {N, H}) | exchanged(N, H) == set(middle)
    assert (set(middle) - {M, 'acdy'}) | exchanged(M, 'acdy') == set(new)
    print("All eight hull triangles, three meshes and marked passages verified.")


if __name__ == '__main__':
    main()
