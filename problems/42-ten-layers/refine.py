"""Further checks on the two cubes and the outside pair, including idles."""
from collections import Counter

from inclusions import mappings, witnesses
from jointmarks import basis, cube_pin, size
from projections import require
from transfer import network, orbit

TESTS = {"Side380A": 17, "Side380B": 17, "Side380C": 17, "Side416A": 17,
         "Side382A": 17, "Side382C": 17, "Side362A": 17, "Side404G": 17,
         "Full570": 18}


def covered(label, required, allowed, full, count):
    """Require a disjoint cover, with the exact previously generated labels."""
    wanted = set(required)
    tests = mappings(label, allowed, full, pinned_pair=(16, 17))
    require(len(tests) == count, "wrong number of further tests")
    for row in tests:
        group = orbit(row)
        require(row in group and group <= wanted, "overlapping or surplus orbit")
        wanted -= group
    require(not wanted, f"missing matching in {label}")
    witnesses(label, basis(3), tests)
    print(label, len(tests), "orbits,", len(required), "labeled matchings", flush=True)


def frontier(full, closed, later, allowed):
    require(len(closed) == 4422, "earlier fourth cut")
    require(Counter(later.values()) == {540: 1152, 541: 1416, 543: 1368, 544: 2160},
            "wrong counts through 545")
    earlier = orbit(network("PairLoose", 18, 11)[3]) | orbit(network("Pair541", 18, 11)[3])
    require(len(earlier) == 48 and all(later.get(row) == 541 for row in earlier),
            "missing earlier 541 tests")
    for v, count in ((540, 24), (541, 38), (543, 28), (544, 60)):
        rows = {row for row, volume in later.items() if volume == v}
        covered(f"end{v}", rows-earlier, allowed, full, count)
    return closed | set(later)


def further(full, lifted, small, allowed):
    require(Counter(a for a, _ in lifted.values() if 360 <= a <= 364) ==
            {360: 2988, 362: 5328, 364: 1872}, "wrong minimum profiles")
    require(Counter(a+b for a, b in lifted.values() if 760 <= a+b <= 765) ==
            {760: 1107, 761: 2376, 764: 1296, 765: 4320}, "wrong sum profiles")
    single = {r for r, (a, b) in lifted.items() if a <= 364}
    pair = {r for r, (a, b) in lifted.items() if a+b <= 765}
    require((len(single), len(pair), len(single | pair)) == (15414, 14805, 20421),
            "inconsistent counts")
    rest = {r for r in (single | pair) - small
            if lifted[r][0] > 359 and sum(lifted[r]) > 759}
    require(len(rest) == 9027, "wrong remainder after earlier exclusions")
    for key, count, tag in ((360, 68, "side"), (362, 126, "side"), (364, 48, "side"),
                            (760, 2, "total"), (761, 8, "total")):
        rows = {r for r in rest
                if (lifted[r][0] if tag == "side" else sum(lifted[r])) == key}
        covered(f"{tag}{key}", rows, allowed, full, count)
        rest -= rows
    require(not rest, "joint count gap")
    return single | pair


def outside(process, known):
    """The lower 365 for the outside count permits a cutoff of 520 on the cube."""
    maxima, keep, rows, full = cube_pin(process, 520)
    require((len(maxima), len(keep), len(rows)) == (6993, 9933, 26034), "cube-side counts")
    low = {x for x in full if not (x >> 16 & 1)}
    top = {x for x in full if x >> 15 & 1}
    through = summed = 0
    for row in rows:
        c = size(top, row)
        a = size(low, row)
        require(c <= 520, "excess row")
        through += c <= 501
        summed += a+c <= 885
        if c <= 501 or a+c <= 885:
            reduced = tuple(edge for edge in row if edge != (16, 17))
            require(reduced in known, "uncovered opposite endpoint")
    require((through, summed) == (5064, 7830), "wrong opposite coverage")


def audit(process, lifted, full, closed, later, allowed):
    small = frontier(full, closed, later, allowed)
    joint = further(full, lifted, small, allowed)
    require((len(small), len(small & joint), len(small | joint)) == (10518, 7422, 23517),
            "wrong overlap")
    outside(process, small | joint)
    print("All 23,517 reduced matchings covered. Cube pin at least 502, mixed sum at least 886.")
