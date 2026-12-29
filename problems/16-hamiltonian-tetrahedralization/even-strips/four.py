"""A four-column replacement test. Python 3.10+, standard library.

Digits 0 through 4 denote the chain sites, p the apex and a,b the row tips.
The five lines in RULES are exactly the five lines in the paper.
"""
from collections import Counter
from itertools import combinations

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

Y = "p01234"
LABELS = Y + "ab"
QUADS = list(combinations(Y, 4))
RULES = (
    "pa3/24 pa2/14 pa1/04",
    "pa2/13 pa3/14 pa1/04",
    "pa3/24 pb2/13 pa2/14 pb1/03",
    "pa3/24 pb2/13 pb1/03 p23/14",
    "pa2/13 p2/b13 pb3/14 pb1/04",
)


def transforms(rule):
    for order in ("01234", "43210"):
        for tips in ("ab", "ba"):
            yield rule.translate(str.maketrans("01234ab", order+tips))


def det(args):
    """Return a constant sign times a single variable or a constant sign."""
    ids = [LABELS.index(i) for i in args]
    assert len(set(ids)) == 4
    inversions = sum(u > v for u, v in combinations(ids, 2))
    parity = (-1)**inversions
    assert "a" not in args or "b" not in args
    if "a" in args or "b" in args:
        return (parity if "a" in args else -parity), 0
    quad = tuple(LABELS[i] for i in sorted(ids))
    return parity, 1 << QUADS.index(quad)


def relations():
    """Three-term determinant identities on six distinct labels."""
    rows = []
    for tip in "ab":
        labels = Y+tip
        for u, v in combinations(labels, 2):
            rest = [q for q in labels if q not in (u, v)]
            for i, j, k, l in combinations(rest, 4):
                row = []
                for x, y, z, w, sign in [(i,j,k,l,1), (i,k,j,l,-1), (i,l,j,k,1)]:
                    a, p = det(u+v+x+y)
                    b, q = det(u+v+z+w)
                    row.append((sign*a*b, p ^ q))
                rows.append(row)
    return rows


def sign(word, item):
    factor, mask = item
    return -factor if (word & mask).bit_count() % 2 else factor


def cases():
    rows = relations()
    for word in range(1 << len(QUADS)):
        for a, b, c in rows:
            if sign(word, a) == sign(word, b) == sign(word, c):
                break
        else:
            yield word


def legal(word, left, right):
    """Check the signs of the unique affine dependence on five sites."""
    row = left+right
    assert len(row) == len(set(row)) == 5 and {len(left), len(right)} == {2, 3}
    signs = []
    for i in range(5):
        value = sign(word, det(row[:i]+row[i+1:]))
        signs.append((-1)**i * value)
    return signs == [signs[0]]*len(left) + [-signs[0]]*len(right)


def replace(cells, left, right):
    sites = frozenset(left+right)
    old = {sites-{x} for x in right}
    new = {sites-{x} for x in left}
    assert old <= cells and not new & cells
    return (cells-old) | new


def paths(cells):
    """Check four single visits, then a disjoint pair covering every cell."""
    adjacent = {t: {u for u in cells if len(t & u) == 3} for t in cells}

    def owner(side):
        t, = (t for t in cells if set("p"+side) <= t)
        return t

    def exists(u, v, remaining, second=None):
        if u == v:
            if second is None:
                return not remaining
            a, b = second
            return a in remaining and b in remaining and exists(a, b, remaining-{a})
        return any(exists(w, v, remaining-{w}, second)
                   for w in adjacent[u] & remaining)

    x, y, z, w = map(owner, ("a0", "a4", "b0", "b4"))
    for first in (x, y):
        for last in (z, w):
            assert exists(first, last, cells-{first})
    assert exists(x, y, cells-{x}, (z, w))


def main():
    patterns = set(cases())
    assert len(patterns) == 148
    start = {frozenset("p"+tip+str(i)+str(i+1)) for tip in "ab" for i in range(4)}
    costs = Counter()
    for rule in RULES:
        for text in transforms(rule):
            steps = [move.split("/") for move in text.split()]
            current = set(start)
            for a, b in steps:
                current = replace(current, a, b)
            paths(current)
            covered = {word for word in patterns
                       if all(legal(word, a, b) for a, b in steps)}
            patterns -= covered
            costs[len(steps)] += len(covered)
    assert not patterns
    assert costs == {3: 100, 4: 48}
    print("148 sign patterns covered. First success by length", dict(costs))
    print("Checked four single visits and the two separate rows for all 20 rules.")


if __name__ == "__main__":
    main()
