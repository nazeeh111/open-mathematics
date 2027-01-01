"""Integer sign certificate for the entire interval 0 < t <= 1/9.

Scale all positions by 1/t, and write s = 1/t - 9. The proof below
uses polynomials in s on the nonnegative half-line, not sampling.
"""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable the assertions for verification.")

BASE = [tuple(v if i == k else 0 for i in range(3))
        for k in range(3) for v in (-5, 5)]
BASE += list(product((-2, 2), repeat=3))
DELTA = [
    (-1, 1, -1), (0, 1, 0), (-1, -1, -1), (1, -1, 0), (1, 0, 1), (0, 0, -1),
    (1, 0, -1), (-1, 1, 0), (-1, 0, 1), (-1, 0, 1), (-1, -1, 1), (0, 1, -1),
    (-1, 0, 0), (-1, 1, 0),
]
VIEW = (6, 6, -5)
SITES = range(14)
FACES = list(combinations(SITES, 3))
LIST = [
    12298, 12322, 6178, 6162, 3090, 3078, 3092, 6164, 6180, 4148, 12336,
    12312, 8472, 8457, 8713, 8744, 8737, 8481, 8496, 305, 177, 180, 149, 85,
]
PATH = [tuple(i for i in SITES if m & (1 << i)) for m in LIST]


def difference(b, a):
    return tuple(u - v for u, v in zip(b, a))


def normal(a, b, c):
    u, v, w = difference(b, a)
    x, y, z = difference(c, a)
    return v*z - w*y, w*x - u*z, u*y - v*x


def dot(a, b):
    return sum(u*v for u, v in zip(a, b))


def signs(X):
    view = {}
    side = {}
    for f in FACES:
        i, j, k = f
        w = normal(X[i], X[j], X[k])
        view[f] = dot(w, VIEW)
        side[f] = tuple(dot(w, difference(p, X[i])) for p in X)
    return side, view


def evaluate(s):
    return signs([tuple((s+9)*v + d for v, d in zip(p, delta))
                  for p, delta in zip(BASE, DELTA)])


def polynomial(values):
    # Return six times the coefficients in ascending degree.
    a, b, c, d = values
    u = b - a
    v = c - 2*b + a
    w = d - 3*c + 3*b - a
    result = [6*a, 6*u - 3*v + 2*w, 3*v - 3*w, w]
    assert a and all(a*z >= 0 for z in result)
    return result


def facets(side):
    return {f for f in FACES if min(side[f]) >= 0 or max(side[f]) <= 0}


def compatible(t, u, side):
    # Each private point has its own weak separator strict there.
    missing = set(t) ^ set(u)
    for f in FACES:
        row = side[f]
        a = [row[i] for i in t]
        b = [row[i] for i in u]
        if (max(a) <= 0 <= min(b)) or (max(b) <= 0 <= min(a)):
            missing = {i for i in missing if row[i] == 0}
            if not missing:
                return True
    return False

def verify():
    assert len(set(PATH)) == 24 and all(len(t) == 4 for t in PATH)
    det, direction = zip(*(evaluate(s) for s in range(4)))
    limits, limiting_view = signs(BASE)
    side, view = det[0], direction[0]
    types = [0]*4
    for i, j, k, v in combinations(SITES, 4):
        coeff = polynomial([d[i, j, k][v] for d in det])
        assert coeff[3] == 6*limits[i, j, k][v]
        types[max(i for i, c in enumerate(coeff) if c)] += 1
    ties = 0
    for f in FACES:
        coeff = polynomial([d[f] for d in direction])
        assert coeff[3] == 0 and coeff[2] == 6*limiting_view[f]
        ties += (coeff[2] == 0)
    assert sum(types) == 1001 and types[3] == 878
    outer = facets(side)
    assert outer == facets(limits) and len(outer) == 24
    assert all(i in set().union(*outer) for i in SITES)
    assert all(compatible(t, u, side) for t, u in combinations(PATH, 2))
    use = {}
    for i, t in enumerate(PATH, 1):
        for f in combinations(t, 3):
            v, = set(t) - set(f)
            use.setdefault(f, []).append((i, v))
    assert {f for f, data in use.items() if len(data) == 1} == outer
    steps = set()
    for f, data in use.items():
        if f in outer:
            continue
        (i, a), (j, b) = data
        assert side[f][a] * side[f][b] < 0
        assert side[f][a] * view[f] > 0
        steps.add((i, j))
    assert len(steps) == 36 and all((i, i+1) in steps for i in range(1, 24))
    # Volume polynomials agree since they have degree at most three
    # with signs already fixed, and agree at four arguments.
    volumes = []
    for d in det:
        total = sum(abs(d[f][0]) for f in outer)
        assert sum(abs(d[t[:3]][t[3]]) for t in PATH) == total
        volumes.append(total)
    flat = [i for i, t in enumerate(PATH, 1) if not limits[t[:3]][t[3]]]
    assert flat == [8, 11, 18]
    # In the original coordinates the 21 survivors cannot even be reordered.
    surviving = {i: set(t) for i, t in enumerate(PATH, 1) if i not in flat}
    for a, b, r in [(6, 7, 5), (16, 17, 15), (24, 24, 23)]:
        for i in {a, b}:
            neighbors = {j for j, u in surviving.items() if len(surviving[i] & u) == 3}
            assert neighbors == {a, b, r} - {i}
    # The relative interior of segment 2,12 meets that of 4,11.
    # The first diagonal belongs to cell 9 and the other to cell 7.
    assert {2, 12} <= surviving[9] and {4, 11} <= surviving[7]
    assert all(4*a + 5*b == 4*c + 5*d for a, b, c, d in
               zip(BASE[2], BASE[12], BASE[4], BASE[11]))
    print("Determinant counts by degree", types)
    print("Projection tests and ties at the limit", len(FACES), ties)
    print("Facets, pairs of cells, forward internal faces", len(outer), 276, len(steps))
    print("Coefficients of sixfold volume", [v//6 for v in polynomial(volumes)])
    print("Flattened cells", flat)


if __name__ == "__main__":
    verify()
