"""Exhaustive transfer from tests on 17 wires to partial fourth layers on 18."""
from itertools import permutations
from pathlib import Path

from projections import free, matchings, require
from suffix import Formula, chain, outputs, relabel, window
from transfer import F, R, S, U, V, cube, network, orbit

HERE = Path(__file__).resolve().parent
# Remove (4,7) and (8,9) from the seven-gate display, in one-based notation.
ANCHORS = tuple(e for e in F if e not in ((3, 6), (7, 8)))


def words(name, n=17):
    rows = (HERE / f"proofs/{name}.txt").read_text().splitlines()
    require(all(len(s) == n and set(s) <= {"0", "1"} for s in rows), "bad test word")
    result = {int(s[::-1], 2) for s in rows}  # wire 1 at the left in the text file
    require(len(result) == len(rows), "repeated test")
    return result


def instance(name, n=17):
    tests = words(name, n)
    order = chain(tests, n)
    domain = relabel(tests, order)
    formula = Formula(n, 6)

    def key(x):
        lo, hi = window(x, n)
        return hi-lo, x

    for x in sorted(domain, key=key):
        formula.add_word(x)
    return formula, order, len(tests)


def image_after(states, row):
    for i, j in row:
        mask = (1 << i) | (1 << j)
        states = {x ^ mask if x >> i & 1 and not x >> j & 1 else x for x in states}
    return states


def relabel_free(tests, pins):
    """Move just the positions unmatched by the anchor gates."""
    mask = sum(1 << i for i in pins)
    for targets in permutations(pins):
        lookup = {z: sum(((z >> i) & 1) << j for i, j in zip(pins, targets))
                  for z in {x & mask for x in tests}}
        moved = {(x & ~mask) | lookup[x & mask] for x in tests}
        require(len(moved) == len(tests), "test relabeling")
        yield moved


def minor(extra, pin):
    """Erase the gate touching pin and rename the surviving outside port U."""
    return tuple(sorted((i, U if j == V else j) for i, j in extra if pin not in (i, j)))


def audit_pattern(tests):
    row = ANCHORS
    small = free(row, 17)
    large = free(row, 18)
    states = outputs(17, cube()+(row,))
    images = {m: image_after(states, m) for m in matchings(small)}
    a, b = 232, 764
    require(len(images) == a, "incomplete matching list")
    wanted = {m for m in images if (R, U) not in m}
    require(len(wanted) == 206, "wrong number of required inclusions")
    blocked = set()
    for z in relabel_free(tests, small):
        for m in wanted - blocked:
            if z <= images[m]:
                blocked.add(m)
        if blocked == wanted:
            break
    require(blocked == wanted, f"missing {len(wanted-blocked)} minors")
    count = 0
    for m in matchings(large):
        require(minor(m, U) in blocked or minor(m, V) in blocked,
                f"uncovered matching {m}")
        count += 1
    require(count == b, "incomplete coverage")
    rows = {tuple(sorted(p + m)) for p in orbit(row) for m in matchings(free(p, 18))}
    print(f"Lift17: {len(tests)} words, {len(blocked)} of {a} minors certified, "
          f"all {b} matchings covered, {len(rows)} after labels")
    return rows


def audit():
    ms = outputs(17, network("M4", 17, 4))
    mr = outputs(17, network("M0", 17, 4))
    mask = (1 << S) | (1 << U)
    swapped = {x ^ mask if (x >> S ^ x >> U) & 1 else x for x in mr}
    tests = words("Lift17")
    require(len(tests) == 331 and tests <= ms and tests <= swapped, "17-wire inclusion")
    relabel(tests, chain(tests, 17))
    total = audit_pattern(tests)
    require((len(total), sum(len(r) == 9 for r in total)) == (54648, 7452), "orbit count")
    print("54,648 fourth matchings covered after symmetry, of which 7,452 are perfect")
    return total


if __name__ == "__main__":
    audit()
