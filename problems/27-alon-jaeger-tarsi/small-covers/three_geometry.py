"""Two finite checks for the exceptional four-dimensional cover, over F_5.

All vectors are tuples in the indicated coordinate system.  The fourth
coordinate of an affine point is one.  Hyperplanes are kernels.  No input
file or solver is needed.
"""
from collections import Counter
from itertools import combinations, product

Q = range(5)
ZERO = (0, 0, 0)


def add(u, v, a=1):
    return tuple((x + a*y) % 5 for x, y in zip(u, v))


def dot(u, v):
    return sum(x*y for x, y in zip(u, v)) % 5


def point(v):
    inv = pow(next(x for x in v if x), -1, 5)
    return tuple(x*inv % 5 for x in v)


def projective(n):
    return [v for v in product(Q, repeat=n) if next(filter(bool, v), 0) == 1]


def verify_model(labels, planes):
    """Reconstruct the five vertex indices from the five six-point planes."""
    if len(planes) != 5:
        raise ValueError("Number of planes")
    edges = {}
    special = []
    for v in labels:
        u = tuple(i for i, h in enumerate(planes) if dot(v, h))
        if not u:
            # The special point does not belong to any of the planes.
            raise ValueError("Common point")
        if len(u) == 5:
            special.append(point(v))
        elif len(u) == 2 and u not in edges:
            edges[u] = point(v)
        else:
            raise ValueError("Incidence")
    if len(special) != 1 or len(edges) != 10:
        raise ValueError("Missing edge")
    # Normalize the four star labels w_i, then verify w_i-w_j and sum w_i.
    star = [edges[0, 4]]
    for i in range(1, 4):
        v = edges[i, 4]
        scalars = [a for a in range(1, 5) if point(add(star[0], v, -a)) == edges[0, i]]
        if len(scalars) != 1:
            raise ValueError("Star normalization")
        star.append(tuple(x*scalars[0] % 5 for x in v))
    for i, j in combinations(range(4), 2):
        if point(add(star[i], star[j], -1)) != edges[i, j]:
            raise ValueError("Edge label")
    if point(tuple(sum(col) % 5 for col in zip(*star))) != special[0]:
        raise ValueError("Sum label")
    # All labels are in this span and the fixed labels span dimension four.


def cliques(prefix, choices, compatible):
    if len(prefix) == 5:
        yield prefix
        return
    for i, x in enumerate(choices):
        if len(prefix) + len(choices) - i < 5:
            break
        rest = [y for y in choices[i+1:] if y in compatible[x]]
        yield from cliques(prefix + [x], rest, compatible)


def classify():
    pg = projective(3)
    axes = [(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1)]
    lines = [{v for v in pg if not dot(v, h)} for h in pg]
    normals = projective(4)
    tally = Counter()
    for pair in combinations([v for v in pg if v not in axes], 2):
        local = set(axes + list(pair))
        if any(len(line & local) > 3 for line in lines):
            continue
        tally["planes"] += 1
        # A difference outside the local set must lie on no local secant.
        forbidden = set().union(*(line for line in lines if len(line & local) >= 2)) - local
        pool = [v for v in product(Q, repeat=3) if any(v) and point(v) not in forbidden]
        compatible = {x: {y for y in pool if x != y and
                          point(add(x, y, -1)) not in forbidden} for x in pool}
        for affine in cliques([ZERO], pool, compatible):
            tally["cliques"] += 1
            # A line meeting the affine part has a direction at infinity.
            if any(1 + k + (d in local) > 3 for x in affine
                   for d, k in Counter(point(add(x, y, -1))
                                       for y in affine if y != x).items()):
                continue
            labels = [v + (0,) for v in local] + [v + (1,) for v in affine]
            sizes = [sum(dot(h, v) == 0 for v in labels) for h in normals]
            if max(sizes) > 6:
                continue
            if min(sizes) == 0:
                raise ValueError("Difference test did not give coverage")
            verify_model(labels, [h for h, k in zip(normals, sizes) if k == 6])
            tally["models"] += 1
    if tally != {"planes": 258, "cliques": 1944, "models": 240}:
        raise ValueError(tally)
    print("Rank four", dict(tally))


def lifts():
    """For each choice of six forbidden differences, collect attainable sums."""
    words = []
    for x in product(range(1, 5), repeat=4):
        diffs = tuple((a-b) % 5 for a, b in combinations(x, 2))
        words.append((diffs, 1 << (sum(x) % 5), x[0]))
    results = [[], []]
    for shifts in product(Q, repeat=6):
        mask = [0, 0]
        for d, s, x in words:
            if all(a != b for a, b in zip(d, shifts)):
                mask[0] |= s
                if x != 1:
                    mask[1] |= s
            if mask[1] == 31:
                break
        for j in (0, 1):
            if mask[j] != 31:
                results[j].append((shifts, mask[j]))
    base = ((0,)*6, 1)
    if results != [[base], [base, ((1, 1, 1, 0, 0, 0), 2)]]:
        raise ValueError(results)
    print("Lift exceptions (shift vector, bit mask of sums)", results)


if __name__ == "__main__":
    classify()
    lifts()
