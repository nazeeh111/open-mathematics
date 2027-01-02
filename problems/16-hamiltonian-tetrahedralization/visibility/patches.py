"""Independent finite check of the one- and two-neighbor tests in Lemma 2.2.

Compare the flip rule with all marked traversals of fillings with the same
boundary. Include coplanarities. Global reversal of determinant signs is
immaterial. No files, numerical tolerances or external packages are used.
"""
from collections import Counter
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def mask(items):
    return sum(1 << i for i in items)


def subsets(n, k):
    return [mask(t) for t in combinations(range(n), k)]


def bits(t):
    while t:
        b = t & -t
        yield b
        t ^= b


def indices(t):
    return [b.bit_length()-1 for b in bits(t)]


def faces(t):
    return tuple(t ^ b for b in bits(t))


def sign(z):
    return (z > 0) - (z < 0)


def canonical(row):
    return row if next(x for x in row if x) > 0 else tuple(-x for x in row)


def circuits(row, n):
    """Signed supports of the alternating four-minors of each five-set."""
    chi = dict(zip(subsets(n, 4), row))
    result = set()
    for five in subsets(n, 5):
        a = b = 0
        for j, v in enumerate(bits(five)):
            z = chi[five ^ v] * (-1)**j
            if z > 0:
                a |= v
            if z < 0:
                b |= v
        if a | b:
            if min(a.bit_count(), b.bit_count()) < 2:
                return None  # A point in the convex hull of the others.
            result.add(tuple(sorted((a, b))))
    return result


def candidates(n):
    """Enumerate a superset of all realizable determinant sign tables."""
    if n == 5:
        for row in product((-1, 0, 1), repeat=5):
            if any(row):
                yield canonical(row)
        return
    # In a 6 by 2 Gale matrix, order the distinct nonzero row directions
    # modulo pi. Rotate the first nonzero direction to the start. Ties,
    # opposite vectors and zero rows are allowed. Negating every row is
    # immaterial, so the first nonzero row can have sign +.
    assert n == 6
    full = (1 << n)-1
    pairs = [indices(full ^ t) for t in subsets(n, 4)]
    for size in range(2, n+1):
        for active in combinations(range(n), size):
            for k in range(2, size+1):
                for ranks in product(range(k), repeat=size-1):
                    if len({0, *ranks}) != k:
                        continue
                    angle = dict(zip(active, (0,) + ranks))
                    # A primal minor agrees with the complementary minor
                    # up to the shuffle sign and a global orientation.
                    base = [(-1)**(i+j) * sign(angle[j]-angle[i])
                            if i in angle and j in angle else 0 for i, j in pairs]
                    for s in product((-1, 1), repeat=size-1):
                        direction = dict(zip(active, (1,) + s))
                        yield canonical(tuple(
                            c * direction[i] * direction[j] if c else 0
                            for c, (i, j) in zip(base, pairs)))


def determinant(points):
    a, b, c, d = points
    (r, s, t), (u, v, w), (x, y, z) = [
        tuple(j-k for j, k in zip(p, a)) for p in (b, c, d)
    ]
    return r*(v*z-w*y) + s*(w*x-u*z) + t*(u*y-v*x)


def examples(n):
    """Explicit witnesses from the two solids, in the paper's notation."""
    words = {
        5: [(3, "01234 01246")],
        6: [(3, "012345 012346 012347 012367 012368 012369 "
                "01236C 012467 01247C 01267C 01269A"),
            (5, "012467")],
    }
    result = set()
    for radius, labels in words[n]:
        axes = [tuple(a if i == j else 0 for i in range(3))
                for j in range(3) for a in (-radius, radius)]
        sites = axes + list(product((-2, 2), repeat=3))
        for word in labels.split():
            assert len(set(word)) == len(word) == n
            for p in permutations([sites[int(i, 16)] for i in word]):
                result.add(canonical(tuple(sign(determinant(t))
                                           for t in combinations(p, 4))))
    return result


def boundary(mesh):
    counts = Counter(f for t in mesh for f in faces(t))
    if max(counts.values()) > 2:
        return None
    return {f for f, k in counts.items() if k == 1}


def traversal(mesh, a, b):
    def visit(t, left):
        if t & b == b:
            return not left
        return any((t & u).bit_count() == 3 and visit(u, left - {u}) for u in left)

    return any(t & a == a and visit(t, set(mesh) - {t}) for t in mesh)


def fillings(n, old, a, b):
    """Enumerate without the flip criterion. Return in order of size."""
    bd = boundary(old)
    # At most three possible interior edges for a patch on six sites.
    for k in range(1, 7):
        for cells in combinations(subsets(n, 4), k):
            if boundary(cells) == bd and traversal(cells, a, b):
                yield cells


def tests(n):
    # Indices 0,...,5 denote a,b,c,d,x,y. The face acd is unused.
    h, m = mask((0, 1, 2, 3)), mask((0, 2, 3, 4))
    if n == 5:
        for a, b in combinations(sorted(set(faces(h)) - {h & m}), 2):
            yield "one", (h, m), a, b
    tip = n-1  # tip x again in the three-cell ring
    yield ("ring" if tip == 4 else "two",
           (h, m, mask((1, 2, 3, tip))), mask((0, 1, 2)), mask((0, 1, 3)))


def verify(n):
    tables = [(kind, old, list(fillings(n, old, a, b))) for kind, old, a, b in tests(n)]
    rows = {r for r in set(candidates(n)) if circuits(r, n) is not None}
    assert len(rows) == (25 if n == 5 else 2337)
    assert rows == examples(n)
    counts = Counter()
    flat = 0
    for row in rows:
        signs = circuits(row, n)
        chi = dict(zip(subsets(n, 4), row))

        def compatible(x, y):
            return not any((x & a == a and y & b == b) or
                           (x & b == b and y & a == a) for a, b in signs)

        def valid(mesh):
            return (all(chi[t] for t in mesh) and
                    all(compatible(x, y) for x, y in combinations(mesh, 2)))

        def flip(x, y):
            shared, tips = x & y, x ^ y
            assert shared.bit_count() == 3 and tips.bit_count() == 2
            return tuple(sorted((shared, tips))) in signs

        for kind, old, choices in tables:
            if not valid(old):
                continue
            flat += int(0 in row)
            found = next((len(ts) for ts in choices if valid(ts)), 0)
            h, m = old[:2]
            if kind == "one":
                predicted = 3 if flip(h, m) else 0
            elif kind == "ring":
                predicted = 2
            else:
                other = old[2]
                left = flip(h, m) and flip(mask((1, 2, 3, 4)), other)
                right = flip(h, other) and flip(mask((0, 2, 3, 5)), m)
                predicted = 5 if left or right else 0
            assert found == predicted, (row, old, found, predicted)
            counts[kind, found] += 1

    if n == 5:
        assert counts == {("one", 0): 18, ("one", 3): 3, ("ring", 2): 1} and flat == 9
    else:
        assert counts == {("two", 0): 206, ("two", 5): 11} and flat == 153
    print(n, "sites,", len(rows), "sign tables,", sum(counts.values()), "patch tests,",
          flat, "with coplanarities")
    print("Type and minimum size (zero means impossible)", sorted(counts.items()))


if __name__ == "__main__":
    verify(5)
    verify(6)
