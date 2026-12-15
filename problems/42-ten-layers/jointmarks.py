"""Fourth matchings of two 8-cubes and a pair with small joint projection counts.

The ceiling is on the sum of two *distinct-word* counts at a cut.
It does not constrain the number of gates.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path

from catalogue import relabel, table
from check import parse_rows
from covers import image_after
from inclusions import mappings, witnesses
from lowcuts import variants
from projections import drop, free, mark, matchings, require, sorts
from suffix import outputs
from third import enumerate_rows
from transfer import network, orbit

TOTAL = 741
EXPECTED = {(336, 336): 6, (350, 391): 72, (354, 354): 24, (354, 374): 48,
            (356, 356): 36, (358, 358): 144, (360, 360): 324,
            (362, 362): 432, (364, 364): 144, (369, 369): 36}
CASES = ("Pair521", "Pair541", "Pair546")


def basis(k):
    """Two k-dimensional cubes and the pair on the last two wires."""
    u = 2 << k
    return tuple(tuple((i, i+(1 << j)) for i in range(u) if not i >> j & 1)
                 + (((u, u+1),) if j == 0 else ()) for j in range(k))


def projected(row, n):
    """Deleting a pinned comparator simply routes its other input."""
    for gone in (n-1, n-2):
        yield tuple((i, j-(j > gone)) for i, j in row if gone not in (i, j))


def extensions(row, n):
    """Add the missing endpoint to any idle cube port or leave it idle."""
    u, v = n-2, n-1
    for i in (-1,)+free(row, n-1):
        if i == u:
            continue  # a repeat of the original outside pair
        r = row + (((i, v),) if i >= 0 else ())
        yield tuple(sorted(r))
        yield tuple(sorted((a, u+v-b if b >= u else b) for a, b in r))


def size(domain, row):
    # Simultaneous comparison using the permutation that swaps all partners.
    p = list(range(18))
    low = 0
    for i, j in row:
        p[i], p[j] = j, i
        low |= 1 << i
    left, right = table(p)
    return len({(x & y) | ((x | y) & ~low) for x in domain
                for y in (left[x & 511] | right[x >> 9],)})


def small(process, k, total):
    n = (2 << k)+2
    base = basis(k)
    domain = outputs(n-1, tuple(tuple(e for e in r if e[1] < n-2) for r in base))
    cap = total//2
    _, maximum = enumerate_rows(process, n-1, domain, cap)

    @lru_cache(None)
    def measure(q):
        return size(domain, q)

    pending = list(maximum)
    rows = set()
    while pending:
        q = pending.pop()
        if q in rows or measure(q) > cap:
            continue
        rows.add(q)
        pending.extend(q[:j]+q[j+1:] for j in range(len(q)))
    lifts = {r for q in rows for r in extensions(q, n)}
    found = {}
    for r in lifts:
        profile = tuple(sorted(measure(q) for q in projected(r, n)))
        if sum(profile) <= total:
            found[r] = profile
    if n == 18:
        require((len(maximum), len(rows), len(lifts)) == (1830, 3018, 16098),
                "wrong projection census")
        require(Counter(found.values()) == EXPECTED, "wrong paired counts")
    else:
        # No deletion, pruning, symmetry, or partner table in this check.
        all_words = outputs(n, base)
        sides = [{x for x in all_words if not (x >> (n-2) & 1)},
                 {x for x in all_words if x >> (n-1) & 1}]
        brute = {}
        for r in matchings(range(n)):
            if (n-2, n-1) in r:
                continue
            profile = tuple(sorted(len(image_after(s, r)) for s in sides))
            if sum(profile) <= total:
                brute[r] = profile
        require(brute == found, "paired projection control failed")
    return found


def audit(process):
    for k, s, count in ((1, 24, 1), (2, 94, 124)):
        require(len(small(process, k, s)) == count, "small control count")
    found = small(process, 3, TOTAL)
    base = basis(3)
    full = outputs(18, base)
    require(base == network("B4", 18, 4)[:3], "wrong opening")

    # Each old obstruction is checked in its own right in the families stage.
    known = orbit(network("B4", 18, 4)[3])
    for label, names in (("green", {"GreenA": 17, "GreenB": 17}),
                         ("more", {"GreenC": 17, "Wing": 18}),
                         ("row350", {"OddY": 18})):
        for row in mappings(label, names, full):
            known.update(orbit(row))
    cube_census(process, full, known)
    rest = set(found)-known
    require(len(rest) == 108, "wrong number beyond previous families")
    targets = {}
    for tag, v, count in (("Pair521", 521, 24), ("PairLoose", 541, 24),
                          ("Pair541", 541, 24), ("Pair546", 546, 36)):
        q = network(tag, 18, 11)
        require(q[:3] == base, "wrong joint prefix")
        row = q[3]
        group = orbit(row)
        require(group <= rest and len(group) == count, "bad joint orbit")
        rest -= group
        targets[tag] = image_after(full, row)
        require(len(targets[tag]) == v, "wrong joint size")
    require(not rest, "missing matching")
    # After reflecting each cube, interchanging cubes, reversing the pair
    # and complementing all bits, the extra gate compares two idle ports.
    p = list(reversed(range(16))) + [17, 16]
    # On the two outside contacts, reversing the bits interchanges
    # the minimum and maximum, and the coordinate reversal alone does
    # not correct their order. Exchange both pairs of exits.
    p[7], p[16] = p[16], p[7]
    p[15], p[17] = p[17], p[15]
    require(relabel(targets["Pair521"], p, 1) < targets["PairLoose"],
            "omitted-gate inclusion failed")
    positives(found)
    print("Joint projection controls at 6 and 10 wires. At 18 wires, 1,266 matchings "
          "through total 741, with 108 in four further orbits.", flush=True)


WITNESSES = Path(__file__).resolve().parent/"networks/pair-projections.txt"


def positives(found):
    """Mark the original pair at the endpoints. Sort each actual projection."""
    left = {(name, k) for name in (*CASES, "PairLoose") for k in (0, 17)}
    sizes = {}
    for line in WITNESSES.read_text(encoding="ascii").splitlines():
        name, gone, *rows = line.split("|")
        k = int(gone)-1
        require((name, k) in left, "bad or repeated projected witness")
        left.remove((name, k))
        q = network(name, 18, 11)
        placed = mark(q, 18, (16, 17))
        require(sorts(18, placed), "bad marked upper witness")
        sorter = tuple(map(tuple, parse_rows(rows, 17, 10)))
        require(sorter[:4] == drop(placed[:4], k) and sorts(17, sorter),
                "17-wire projection does not agree or fails to sort")
        require(len(outputs(17, sorter[:3])) == 800, "wrong opening")
        sizes.setdefault(name, []).append(len(outputs(17, sorter[:4])))
    require(not left, "missing projected sorter")
    for name, pair in sizes.items():
        row = network(name, 18, 11)[3]
        require(tuple(sorted(pair)) == found[row], "projection count mismatch")
    print("Eight separate 17-wire completions verified after endpoint placement.", flush=True)


def cube_census(process, full, known):
    """Every fourth matching through 530, including all submatchings."""
    _, maximum = enumerate_rows(process, 18, full, 530)
    perfect = {504: 6, 506: 36, 509: 108, 512: 144, 515: 72, 518: 72,
               521: 24, 527: 36, 529: 72, 530: 396}
    require(Counter(maximum.values()) == perfect, "wrong perfect cube count")
    selected = {}
    for row, y in variants(full, maximum, 530):
        # Repeating the isolated pair changes nothing in either projection.
        r = tuple(edge for edge in row if edge != (16, 17))
        require(selected.setdefault(r, len(y)) == len(y), "repeat changed size")
    expected = {504: 6, 506: 36, 509: 144, 512: 396, 515: 576, 518: 288,
                521: 24, 527: 36, 529: 144, 530: 432}
    require(Counter(selected.values()) == expected, "wrong reduced cube count")
    closed = known | orbit(network("Pair521", 18, 11)[3])
    require(all(r in closed for r, v in selected.items() if v <= 521),
            "missing cube obstruction through 521")

    # The first six additional representatives have size 527 or 529.
    # The remaining twelve record exactly the next size.
    maps = mappings("cube-small", {"Side371": 17, "MateA17": 17, "Direct17": 17},
                    full, pinned_pair=(16, 17))
    source = Path(__file__).resolve().parent/"networks/cube-small.txt"
    reps, covered, solved = set(), set(), set()
    for line in source.read_text(encoding="ascii").splitlines():
        row = tuple(sorted(parse_rows([line.split("|")[0]], 18, 1)[0]))
        group = orbit(row)
        require(not covered & group and all(selected.get(m, 0) >= 527 for m in group),
                "overlap or mismatch among further cube orbits")
        covered.update(group)
        reps.add(row)
        if row in maps:
            solved.update(group)
    require(covered == {r for r, v in selected.items() if v >= 527} and len(reps) == 18,
            "missing orbit in upper witnesses")
    require(maps <= reps and len(maps) == 8 and
            all(r in solved for r in covered if selected[r] < 530) and
            len(covered-solved) == 396, "incomplete small-cube proofs")
    witnesses("cube-small", basis(3), reps)
    print("Cubes and a pair: 966 perfect, 2,082 with idles after removing repeats. "
          "Through 529, 1,650 mapped to proof cases. At 530, 10 further orbits remain.", flush=True)
