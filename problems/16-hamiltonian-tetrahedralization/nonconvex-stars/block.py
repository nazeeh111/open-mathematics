"""Exhaust the necessary local conditions at one intact group.

Use Python 3.10+ with assertions. This check starts with arbitrary
tetrahedra containing a private site after the isolation lemma. No
restriction to columns, sectors or prescribed contacts is imposed.
All geometry decisions use exact signs.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


RIM = "0123456"
PRIVATE = frozenset("12345")
CROSSINGS = "0312 0412 0512 1423 2534 3645".split()
DEPARTURES = {"02": "120", "24": "234", "26": "236", "46": "456"}
FORBIDDEN = [frozenset(s[:2]) for s in [*CROSSINGS, *DEPARTURES]]


def plane_signs(right):
    """Use 16 times the coordinates in the A,C basis from the paper."""
    xy = {"x": (0, 0), "0": (16, 0), "6": (0, 16)}
    xy["1"] = (16, 240) if right else (240, 16)

    def add(c, l, u, r, v):
        xy[c] = tuple(l*a + r*b for a, b in zip(xy[u], xy[v]))

    add("5", 2, "1", Fraction(1, 16), "6")
    add("3", 1, "1", 2, "5")
    add("2", 1, "1", 3, "3")
    add("4", 2, "3", 1, "5")

    def sign(t):
        (x, y), (a, b), (u, v) = (xy[i] for i in t)
        value = (a-x)*(v-y) - (b-y)*(u-x)
        assert value
        return 1 if value > 0 else -1

    for i, j, a, b in CROSSINGS:
        assert sign(i+j+a) != sign(i+j+b)
        assert sign(a+b+i) != sign(a+b+j)
    assert all(sign(t) < 0 for t in DEPARTURES.values())
    assert all(sign("x"+a+b) > 0 for a, b in combinations(RIM, 2))
    assert all(sign("06"+a) < 0 for a in PRIVATE)
    assert all(sign(t) > 0 for t in ("016", "156", "135", "123", "345"))
    for i in PRIVATE:
        a, b = xy[i]
        assert a+b >= 256
        assert (8*b > 7*(a+b) if right else 8*b < a+b)
    return sign


def annulus():
    """Uppercase A to G are the outer sites. Lowercase a,b are centers."""
    far = "1BC 12C 2CD 23D 3DE 34E 45E 5EF".split()
    for circuit, center in [("01BA", "a"), ("65FG", "b")]:
        far.extend(i+j+center for i, j in zip(circuit, circuit[1:]+circuit[:1]))
    exterior = [frozenset("p"+f) for f in far]
    boundary = set(map(frozenset, far))
    boundary.update(frozenset("p"+a+b) for a, b in zip("ABCDEF", "BCDEFG"))
    boundary.update(frozenset("x"+a+b) for a, b in zip(RIM, RIM[1:]))
    assert len(boundary) == 28 and len(exterior) == len(set(exterior)) == 16
    return exterior, boundary


def owners(cells):
    result = defaultdict(list)
    for t in cells:
        for f in combinations(sorted(t), 3):
            result[frozenset(f)].append(t)
    return result


def overlaps(cells, sign):
    """Two tetrahedra on the same side of a common p-face cannot coexist."""
    bad = set()
    for f, choices in owners(cells).items():
        if "p" not in f or "x" in f:
            continue  # Only planes through p and two rim sites are used.
        a, b = sorted(f-{"p"})
        for c, d in combinations(choices, 2):
            u, = c-f
            v, = d-f
            if sign(a+b+u) == sign(a+b+v):
                bad.add((1 << cells.index(c)) | (1 << cells.index(d)))
    return bad


def local_cases(exterior, boundary):
    # Any owner of a face with a private site lies in the group. Each
    # hull face has one owner. Other triangles have zero or two.
    all_private = [frozenset(q) for q in combinations("px"+RIM, 4) if PRIVATE.intersection(q)]
    cells = [q for q in all_private if not any(e <= q for e in FORBIDDEN)]
    assert len(all_private) == 125 and len(cells) == 20
    fixed, free = owners(exterior), owners(cells)
    restrictions = []
    for f in set(fixed) | set(free) | boundary:
        if f.isdisjoint(PRIVATE):
            continue
        mask = sum(1 << cells.index(c) for c in free[f])
        allowed = {1} if f in boundary else {0, 2}
        residual = {v-len(fixed[f]) for v in allowed if v >= len(fixed[f])}
        if mask:
            restrictions.append((mask, residual))
        else:
            assert 0 in residual

    # The two possible initial directions for site 1 give the same
    # same-side exclusions. All signs used here are strict.
    bad = overlaps(cells, plane_signs(False))
    assert bad == overlaps(cells, plane_signs(True))
    restrictions.sort(key=lambda t: t[0].bit_count())
    incidence_count = 0
    cases = []
    for chosen in range(1 << len(cells)):
        for mask, allowed in restrictions:
            if (chosen & mask).bit_count() not in allowed:
                break
        else:
            incidence_count += 1
            if all(chosen & m != m for m in bad):
                cases.append([c for i, c in enumerate(cells) if chosen & (1 << i)])
    assert incidence_count == 19 and len(cases) == 7
    print("Private quadruples", len(all_private), "candidates", len(cells),
          "incidence solutions", incidence_count, "after sidedness", len(cases))
    return sorted(cases, key=len)


def covers(cells, boundary):
    faces = owners(cells)
    assert all(len(v) <= 2 for v in faces.values())
    single = {f for f, v in faces.items() if len(v) == 1}
    assert boundary <= single
    exits = sorted(single-boundary, key=sorted)
    ends = [cells.index(faces[f][0]) for f in exits]
    assert len(ends) == len(set(ends)) == 4
    neighbors = [sum(1 << j for j, u in enumerate(cells) if len(t & u) == 3)
                 for t in cells]
    full = (1 << len(cells))-1

    def count(rem, a, b, other=()):
        # Build a path from a to b first. If a second path is needed,
        # reserve both its ends, then cover the remaining cells with it.
        if a == b:
            if other:
                return count(rem ^ (1 << a), *other)
            return int(rem == 1 << a)
        terminals = (1 << a) | (1 << b)
        for v in other:
            terminals |= 1 << v
        assert terminals & rem == terminals
        for j, mask in enumerate(neighbors):
            bit = 1 << j
            if rem & bit and (mask & rem).bit_count() < (1 if bit & terminals else 2):
                return 0
        choices = neighbors[a] & rem
        for v in other:
            choices &= ~(1 << v)
        answer = 0
        while choices:
            bit = choices & -choices
            choices -= bit
            answer += count(rem ^ (1 << a), bit.bit_length()-1, b, other)
        return answer

    # An acyclic choice saturating the internal cells needs either two
    # or four exits. The owners are distinct, so there are six single
    # paths to test and three ways of pairing all four exits.
    one = [count(full, i, j) for i, j in combinations(ends, 2)]
    two = [count(full, ends[0], j, tuple(sorted(set(ends[1:])-{j}))) for j in ends[1:]]
    assert len(one) == 6 and len(two) == 3
    assert not any(one+two)
    return ["".join(sorted(f)) for f in exits]


def main():
    fixed, hull = annulus()
    cases = local_cases(fixed, hull)
    assert [len(fixed)+len(c) for c in cases] == [22, 23, 23, 24, 25, 26, 26]
    for inner in cases:
        cells = fixed + inner
        exits = covers(cells, hull)
        print("Cells", len(cells), "exits", ",".join(exits),
              "nine tests, no acyclic completion")
    print("Seven groups, 63 tests passed")


if __name__ == "__main__":
    main()
