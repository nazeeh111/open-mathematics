"""Independent geometry checks for the exceptional list. Run without -O."""
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Assertions required")

F = range(5)
units = range(1, 5)


def affine():
    # Send two doubled directions to the axes.  Translate one of each pair
    # to zero, then scale the two coordinates to make any second offset 1.
    # The remaining directions are thereby permuted, and all are tested.
    points = list(product(F, repeat=2))
    def lines(a, c):
        return sum(1 << i for i, (x, y) in enumerate(points)
                   if (x - a*y - c) % 5 == 0)
    rest = [(a, lines(a, c)) for a in units for c in F]
    all_points = (1 << 25) - 1
    tests = covers = 0
    for h, k in product(range(2), repeat=2):
        axes = sum(1 << i for i, (x, y) in enumerate(points)
                   if x in (0, h) or y in (0, k))
        for four in combinations_with_replacement(rest, 4):
            slopes = [a for a, _ in four]
            if any(slopes.count(a) > 2 for a in units):
                continue
            tests += 1
            (_, a), (_, b), (_, c), (_, d) = four
            if (axes | a | b | c | d) == all_points:
                covers += 1
                assert len(set(slopes)) == 4 and (a & b & c & d)
    assert tests == 25900 and covers
    print("Affine normalized cases, covers", tests, covers)


def pg(n):
    # Last nonzero entry one.
    return [p + (1,) + (0,) * (n - len(p) - 1)
            for i in range(n) for p in product(F, repeat=i)]


def pairing(h, x):
    return sum(a * b for a, b in zip(h, x)) % 5


def flat_masks(points):
    return [sum(1 << i for i, v in enumerate(points) if not pairing(h, v))
            for h in points]


def orbit(labels, p4):
    # The specified triangle, if it comes from a graph triangle, is three
    # differences. Try completing the first two edges to a star explicitly.
    # This avoids inferring the basis from the six-point planes.
    nonzero = [v for i, v in enumerate(p4) if labels & (1 << i)]
    vectors = {tuple(a * t % 5 for t in v) for a in units for v in nonzero}
    u, v = (1, 0, 0, 0), (0, 4, 0, 0)
    def sub(x, y):
        return tuple((a - b) % 5 for a, b in zip(x, y))
    rest = [x for x in vectors if sub(u, x) in vectors and sub(v, x) in vectors]
    for x, y in combinations(rest, 2):
        star = (u, v, x, y)
        proposed = [*star, *(sub(a, b) for a, b in combinations(star, 2)),
                    tuple(sum(row) % 5 for row in zip(*star))]
        if {tuple(a*t % 5 for t in w) for w in proposed for a in units} == vectors:
            return True
    return False


def classify():
    p3, p4 = pg(3), pg(4)
    assert p4[:31] == [p + (0,) for p in p3]
    lines, planes = flat_masks(p3), flat_masks(p4)
    spatial_lines = {a & b for a, b in combinations(planes, 2)}
    assert len(spatial_lines) == 806
    # p3 starts with e1, e2, e1+e2, ..., e3. The affine origin is p4[31].
    fixed = sum(1 << p3.index(v) for v in ((1, 0, 0), (0, 1, 0),
                                          (1, 1, 0), (0, 0, 1)))
    points = p4[32:]
    values = [[pairing(f, p[:3]) for p in points] for f in p3]
    local_count = candidates = passed = 0
    for i, j in combinations([i for i in range(31) if not (fixed >> i) & 1], 2):
        local = fixed | (1 << i) | (1 << j)
        if any((local & line).bit_count() >= 4 for line in lines):
            continue
        local_count += 1
        # A fixed witness distinguishes the four nonzero affine points.
        # All other witnesses must also see 1,2,3,4 in some order so the
        # five evaluations including the affine origin exhaust the field.
        witnesses = [row for row, line in zip(values, lines) if not local & line]
        assert witnesses
        pools = [[a for a in range(124) if witnesses[0][a] == t
                  and all(row[a] for row in witnesses[1:])] for t in units]
        for choice in product(*pools):
            if any(len({row[a] for a in choice}) < 4 for row in witnesses[1:]):
                continue
            candidates += 1
            labels = local | (1 << 31) | sum(1 << (32 + a) for a in choice)
            sizes = [(labels & plane).bit_count() for plane in planes]
            assert min(sizes) >= 1
            if max(sizes) > 6 or any((labels & line).bit_count() >= 4
                                      for line in spatial_lines):
                continue
            passed += 1
            assert sizes.count(6) == 5 and orbit(labels, p4)
    assert (local_count, candidates, passed) == (258, 1944, 240)
    print("Local planes, blocking sets, valid models", local_count, candidates, passed)


def exchange():
    # Precompute caps directly from triples and lines via determinants.
    # Enumerate ordered parts, so an exchange is simply a 3-point overlap.
    points = pg(3)
    frame = {(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)}
    def collinear(a, b, c):
        det = sum(a[i] * (b[(i+1)%3]*c[(i+2)%3] - b[(i+2)%3]*c[(i+1)%3])
                  for i in range(3))
        return det % 5 == 0
    caps, lines = set(), set()
    for quad in combinations(points, 4):
        tests = sum(collinear(*t) for t in combinations(quad, 3))
        if tests == 0:
            caps.add(frozenset(quad))
        if tests == 4:
            lines.add(frozenset(quad))
    totals = []
    for rest in combinations(set(points) - frame, 4):
        eight = frame.union(rest)
        halves = [frozenset(q) for q in combinations(eight, 4)]
        if not lines.isdisjoint(halves):
            continue
        parts = [q for q in halves if q in caps and eight - q in caps]
        assert any(len(a & b) == 3 for a, b in combinations(parts, 2))
        totals.append(len(parts)//2)
    assert (len(totals), min(totals), max(totals)) == (6690, 4, 19)
    print("Eight-point sets with an exchange, min and max partitions",
          len(totals), min(totals), max(totals))


def lifts():
    # Each integer encodes a set of shift vectors, one bit per base-5 index.
    # For each allowed assignment update all the shift vectors it witnesses.
    constraints = list(combinations(range(4), 2))
    masks = [[sum(1 << k for k in range(5**6) if (k // (5**i)) % 5 != t)
              for t in F] for i in range(6)]
    sums = [[0] * 5 for _ in range(2)]
    for x in product(units, repeat=4):
        good = (1 << (5**6)) - 1
        for (i, j), mask in zip(constraints, masks):
            good &= mask[(x[i] - x[j]) % 5]
        sums[0][sum(x) % 5] |= good
        if x[0] != 1:
            sums[1][sum(x) % 5] |= good
    for rep, masks in enumerate(sums):
        exceptional = {tuple(k // 5**i % 5 for i in range(6)) :
                       [s for s, mask in enumerate(masks) if mask >> k & 1]
                       for k in range(5**6) if any(not (mask >> k & 1) for mask in masks)}
        expected = {(0,)*6: [0]}
        if rep:
            expected[(1, 1, 1, 0, 0, 0)] = [1]
        assert exceptional == expected
        print("Repeated edge", bool(rep), "exceptions and sums", exceptional)


if __name__ == "__main__":
    affine()
    classify()
    lifts()
    exchange()
