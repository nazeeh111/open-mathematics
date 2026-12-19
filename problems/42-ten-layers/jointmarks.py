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

TOTAL = 759
SMALLER = 359
FOURTH = 539
EXPECTED = {(336, 336): 6, (350, 391): 72, (354, 354): 24, (354, 374): 48,
            (356, 356): 36, (358, 358): 144, (360, 360): 324,
            (362, 362): 432, (364, 364): 144, (369, 369): 36}
LATE = ("Pair549A", "Pair549B")
CASES = ("Pair521", "Pair541", "Pair546") + LATE
CLOSE = {f"Side373{c}": 17 for c in "ABCDE"}
MORE = ("Side404A", "Side404B", "Side400A", "Side400B", "Side400C", "Side400D",
        "Side375A", "Side375C", "Side375D", *(f"Side402{c}" for c in "ABCDEF"))
SIDE = {**CLOSE, **{key: 17 for key in MORE}, "Full392": 18, "Full399": 18, "Side374A": 17, "Side374B": 17,
        "Full486": 18, "Side371A": 17, "Side371B": 17, "Side395A": 17, "Side395B": 17,
        **{f"Side355{c}": 17 for c in "ABCD"}}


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
        if sum(profile) <= total or (n == 18 and profile[0] <= 369):
            found[r] = profile
    if n == 18:
        for limit, best, lowered, expanded in ((354, 462, 606, 2958),
                                               (355, 606, 750, 3534),
                                               (356, 642, 786, 3642),
                                               (357, 714, 930, 4506),
                                               (359, 858, 1110, 5226),
                                               (370, 1830, 3018, 16098),
                                               (372, 2118, 3306, 17106),
                                               (373, 2478, 3774, 18834),
                                               (374, 2622, 4074, 20430),
                                               (375, 2874, 4578, 23202),
                                               (379, 3990, 5730, 27738),
                                               (380, 4809, 7341, 36693),
                                               (381, 4809, 7485, 37269),
                                               (382, 5673, 9069, 46341)):
            partial = {r for r in rows if measure(r) <= limit}
            require((len(partial.intersection(maximum)), len(partial),
                     len({m for r in partial for m in extensions(r, n)})) ==
                    (best, lowered, expanded), "wrong projection census")
        pairs = Counter(profile for profile in found.values() if sum(profile) <= TOTAL)
        expected = EXPECTED | {
            (352, 393): 504, (371, 371): 144, (373, 373): 576, (354, 395): 1152,
            (374, 374): 156, (375, 375): 252, (355, 396): 288, (376, 376): 72,
            (369, 384): 72, (357, 397): 288, (357, 398): 288, (350, 406): 72,
            (378, 378): 144, (358, 399): 216, (371, 386): 216,
        }
        require(pairs == expected and sum(pairs.values()) == 5706, "wrong paired counts")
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
            if sum(profile) <= total or (n == 18 and profile[0] <= 369):
                brute[r] = profile
        require(brute == found, "paired projection control failed")
    return found


def audit(process):
    for k, s, count in ((1, 24, 1), (2, 94, 124)):
        require(len(small(process, k, s)) == count, "small control count")
    lifted = small(process, 3, 765)
    found = {r: pair for r, pair in lifted.items() if sum(pair) <= 741}
    require(Counter(found.values()) == EXPECTED, "wrong counts through 741")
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
    closed, later = cube_census(process, full, known)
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
    further(lifted, full)
    higher(lifted, full)
    additional(lifted, full, closed)
    positives(lifted)
    off_pair(process, lifted, closed)
    print("Joint projection controls at 6 and 10 wires passed.", flush=True)
    return lifted, full, closed, later


def further(lifted, full):
    """Verify every new orbit on its natural 17-wire pin, or on all 18."""
    first = {r for r, (a, _) in lifted.items() if a == 354}
    require(len(first) == 1800, "wrong 354 lifts")
    for name in ("Pair521", "PairLoose", "Pair541"):
        group = orbit(network(name, 18, 11)[3])
        require(group <= first, "wrong earlier pair")
        first -= group
    side = {name: 17 for name in ("MateA17", "Direct17", "Opp517", "Side395A", "Side395B")}
    proof = mappings("cut354", side, full, pinned_pair=(16, 17))
    require(len(proof) == 48, "wrong number of mapped 354 orbits")
    for row in proof:
        group = orbit(row)
        require(len(group) == 36 and group <= first, "overlap at 354")
        first -= group
    require(not first, "missing 354 lift")

    next_rows = {r for r, (a, _) in lifted.items() if a == 355}
    small = {f"Side355{c}": 17 for c in "ABCD"}
    proof = mappings("cut355", small, full, pinned_pair=(16, 17))
    require(len(proof) == 16 and len(next_rows) == 576, "wrong 355 lift counts")
    for r in proof:
        group = orbit(r)
        require(len(group) == 36 and group <= next_rows, "overlap at 355")
        next_rows -= group
    require(not next_rows, "missing 355 lift")

    # Through total 745, only (371,371) and (352,393) were not
    # counted through 741. The latter was excluded in mates.audit.
    middle = {r for r, pair in lifted.items() if pair == (371, 371)}
    old = mappings("cube-small", {"Side371": 17, "MateA17": 17, "Direct17": 17},
                   full, pinned_pair=(16, 17))
    old = {r for r in old if r in middle}
    proof = mappings("cut371", {"Side371A": 17, "Side371B": 17},
                     full, pinned_pair=(16, 17))
    require(len(old) == 2 and len(proof) == 3, "wrong count at 371")
    for r in old | proof:
        group = orbit(r)
        require(group <= middle, "overlap among side obstructions")
        middle -= group
    require(len(middle) == 36, "wrong remainder at 371")
    for tag in LATE:
        q = network(tag, 18, 11)
        require(q[:3] == basis(3) and len(outputs(18, q[:4])) == 549,
                "wrong 549-word image")
        group = orbit(q[3])
        require(len(group) == 18 and group <= middle, "wrong final orbit")
        middle -= group
    require(not middle, "missing (371,371) lift")
    print("1,800 lifts at 354 and 576 at 355. The sum test through 745 "
          "adds 648 lifts to the 1,266 through 741.", flush=True)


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
    print("Twelve separate 17-wire completions verified after endpoint placement.", flush=True)


def full_census(process, full):
    _, maximum = enumerate_rows(process, 18, full, 545)
    require(len(maximum) == 3414 and Counter(v for v in maximum.values() if v > 539) ==
            {540: 576, 541: 504, 543: 144, 544: 504}, "perfect counts through 545")
    selected = {}
    for row, y in variants(full, maximum, 545):
        # Repeating the isolated pair changes nothing in either projection.
        r = tuple(edge for edge in row if edge != (16, 17))
        require(selected.setdefault(r, len(y)) == len(y), "repeat changed size")
    return maximum, selected


def cube_census(process, full, known):
    """Every fourth matching through the full-image threshold, including all submatchings."""
    maximum, selected = full_census(process, full)
    later = {r: v for r, v in selected.items() if v > FOURTH}
    selected = {r: v for r, v in selected.items() if v <= FOURTH}
    maximum = {r: v for r, v in maximum.items() if v <= FOURTH}
    perfect = {504: 6, 506: 36, 509: 108, 512: 144, 515: 72, 518: 72,
               521: 24, 527: 36, 529: 72, 530: 396, 531: 144,
               532: 72, 533: 144, 535: 36, 538: 180, 539: 144}
    require(Counter(maximum.values()) == perfect, "wrong perfect cube count")
    expected = {504: 6, 506: 36, 509: 144, 512: 396, 515: 576, 518: 288,
                521: 24, 527: 36, 529: 144, 530: 432, 531: 288,
                532: 72, 533: 540, 535: 144, 536: 432, 538: 288, 539: 576}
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
    require(covered == {r for r, v in selected.items() if 527 <= v <= 530} and len(reps) == 18,
            "missing orbit in upper witnesses")
    require(maps <= reps and len(maps) == 8 and
            all(r in solved for r in covered if selected[r] < 530) and
            len(covered-solved) == 396, "incomplete small-cube proofs")
    pins = mappings("cut530", CLOSE, full, pinned_pair=(16, 17))
    shared = mappings("shared530", {"Full486": 18}, full)
    require(len(pins) == 8 and len(shared) == 2 and not pins & shared,
            "wrong maps at size 530")
    for row in pins | shared:
        group = orbit(row)
        require(group <= covered-solved and
                len(group) in ((18, 36) if row in pins else (72,)), "disjointness at 530")
        solved.update(group)
    require(solved == covered, "incomplete coverage at 530")
    witnesses("cube-small", basis(3), reps)
    pins = mappings("cut531", {"Side374A": 17, "Side374B": 17}, full, pinned_pair=(16, 17))
    blocks = {r for r, v in selected.items() if v == 531}
    paired = set().union(*(orbit(r) for r in pins))
    require(paired <= blocks and len(paired) == 144, "wrong 374 side at 531")
    rest = blocks - paired
    require(sum(len(r) == 9 for r in rest) == 72, "wrong perfect count in remainder")
    single = outputs(17, tuple(tuple(e for e in row if e[1] < 16) for row in basis(3)))
    count = 0
    while rest:
        row = min(rest)
        group = orbit(row)
        require(len(group) == 36 and group <= rest, "wrong orbit at 531")
        require(all(size(single, t) == 404 for r in group for t in projected(r, 18)),
                "wrong further profile at 531")
        rest -= group
        count += 1
    require(count == 4, "wrong remaining 531 orbit count")
    # Disjoint maps for the other four 531 orbits and the larger images.
    remaining = {r for r, v in selected.items() if v >= 531} - paired
    names = {tag: 17 for tag in (*MORE, "Side355A", "Side355B", "Side355D",
                                 "Side373D", "Side373E", "GreenA", "GreenB", "Mate17")}
    for label, counts in (
            ("end532", {531: 144, 532: 72}),
            ("end533", {533: 540}),
            ("end535", {535: 144}),
            ("end536", {536: 432}),
            ("end538", {538: 288}),
            ("end539", {539: 576}),
    ):
        tested = mappings(label, names, full, pinned_pair=(16, 17))
        totals = Counter()
        for row in tested:
            group = orbit(row)
            require(group <= remaining and all(selected[r] == selected[row] for r in group),
                    "overlap or image mismatch in further cube tests")
            remaining -= group
            totals[selected[row]] += len(group)
        require(totals == counts, "wrong further cube counts")
        witnesses(label, basis(3), tested)
    require(not remaining, "missing cube matching")
    print(f"Cubes and a pair through {FOURTH},", len(maximum), "perfect and",
          len(selected), "allowing idles and deleting repeats. All excluded.", flush=True)
    return set(selected), later


def higher(lifted, full):
    """Verify the common tests on the fourteen 552-word orbits and the rest."""
    # Those at 530 have been accounted for in cube_census.
    total = {r for r, p in lifted.items() if p == (373, 373)}
    old = {r for r in total if size(full, r) == 530}
    require(len(total) == 576 and len(old) == 288, "bad 373 totals")
    rest = total-old
    proof = mappings("shared552", {"Full392": 18, "Full399": 18}, full)
    require(len(proof) == 14, "wrong shared test count")
    for r in proof:
        group = orbit(r)
        require(size(full, r) == 552 and group <= rest, "wrong 552 orbit")
        rest -= group
    require(not rest, "missing 373 orbit")
    witnesses("shared552", basis(3), proof)
    # The additional 1,152 cases (354,395) are among the 1,800
    # already excluded by the first part of further.
    rest = {r for r, p in lifted.items() if p == (374, 374)}
    require(len(rest) == 156, "bad 374 totals")
    pins = mappings("cut531", {"Side374A": 17, "Side374B": 17}, full, pinned_pair=(16, 17))
    require(len(pins) == 8, "wrong pin count")
    for r in pins:
        group = orbit(r)
        require(size(full, r) == 531 and len(group) == 18 and group <= rest,
                "wrong 531 orbit")
        rest -= group
    row = tuple((i, i+8) for i in range(1, 8))
    target = image_after(full, row)
    other = outputs(18, network("Pair541", 18, 11)[:4])
    require(rest == orbit(row) and len(rest) == 12, "wrong final 374 orbit")
    require(len(target) == 561 and other < target, "missing Pair541 inclusion")
    witnesses("one561", basis(3), {row})
    witnesses("cut531", basis(3), pins)
    print("Joint counts through 749, all 3,798 matchings covered.", flush=True)


def additional(lifted, full, closed):
    """Cover the rest through smaller count 359 or sum 759, including idles."""
    sizes = Counter(a for a, b in lifted.values() if a <= SMALLER)
    require(sizes == {336: 6, 350: 144, 352: 1008, 354: 1800, 355: 576,
                      356: 108, 357: 864, 358: 720}, "wrong smaller projection counts")
    near = {r for r, (a, _) in lifted.items() if 356 <= a <= SMALLER}
    joint = {r for r, (a, b) in lifted.items() if a > SMALLER and 750 <= a+b <= TOTAL}
    require(len(near & closed) == 324 and len(joint & closed) == 252, "wrong overlap")
    # Smaller counts through 353 were covered by the earlier projection tests.
    # Values 354 and 355 were handled in further(), and sums through 749 above.
    for label, target, names, counts in (
            ("side359", near, {"GreenA": 17, "GreenB": 17, "Side355B": 17, "Side355D": 17},
             {(356, 412): 72, (357, 397): 288, (357, 398): 216, (357, 412): 288,
              (358, 399): 144, (358, 414): 360}),
            ("total759", joint, {"Group382": 18, "Full399": 18, "Side371A": 17, "Side371B": 17},
             {(369, 384): 72, (371, 386): 216, (376, 376): 72, (378, 378): 144}),
    ):
        rest = target - closed
        require(Counter(lifted[r] for r in rest) == counts, "wrong further profiles")
        tests = mappings(label, names, full, pinned_pair=(16, 17))
        for row in tests:
            group = orbit(row)
            require(group <= rest and all(lifted[r] == lifted[row] for r in group),
                    "overlap or mismatch in further projections")
            rest -= group
        require(not rest, "incomplete projection exclusions")
        witnesses(label, basis(3), tests)
    print("All 5,226 lifts through 359 and all 5,706 lifts through sum 759 excluded.", flush=True)


def cube_pin(process, cutoff):
    """Pin through a cube instead of through the ordered outside pair."""
    from third import direct

    for k, expect in ((1, 12), (2, 50), (3, 468)):
        a = 1 << k
        n = 2*a + 2
        base = basis(k)
        # Keep all full words whose second cube is nonempty. Its top is one.
        full = outputs(n, base)
        gone = n-3
        limit = cutoff if k == 3 else expect + 4
        domain = outputs(n-1, drop(base, gone))
        pin = {x & ((1 << gone)-1) | (x >> (gone+1) << gone) for x in full if x >> gone & 1}
        require(domain == pin, "bad cube pin")
        lower, maxima = enumerate_rows(process, n-1, domain, limit)
        require(lower <= min(maxima.values()) == expect, "bad cube minimum")
        if k < 3:
            truth = direct(n-1, domain)
            require(maxima == {r: c for r, c in truth.items() if c <= limit}, "wrong maxima")
        keep = dict(maxima)
        todo = list(maxima)
        while todo:
            row = todo.pop()
            for i in range(len(row)):
                sub = row[:i]+row[i+1:]
                if sub not in keep and (v := size(domain, sub)) <= limit:
                    keep[sub] = v
                    todo.append(sub)
        if k < 3:
            require(keep == {r: size(domain, r) for r in matchings(range(n-1))
                             if size(domain, r) <= limit}, "missing submatching")

        def lift(i):
            return i + (i >= gone)

        rows = set()
        for sub in keep:
            part = tuple((lift(i), lift(j)) for i, j in sub)
            for i in (-1,) + free(sub, n-1):
                extra = (tuple(sorted((lift(i), gone))),) if i >= 0 else ()
                rows.add(tuple(sorted(part+extra)))
        if k < 3:
            forced = {x for x in full if x >> gone & 1}
            truth = {r for r in matchings(range(n))
                     if len(image_after(forced, r)) <= limit}
            require(rows == truth, "missing lift")
    return maxima, keep, rows, full


def off_pair(process, lifted, closed):
    maxima, keep, rows, full = cube_pin(process, 497)
    scores = Counter(size(full, r) for r in rows)
    require((len(maxima), len(keep), len(rows)) == (1227, 1533, 3678) and scores == {
        506: 36, 509: 144, 512: 396, 515: 576, 518: 288, 521: 12, 527: 18, 529: 108,
        530: 288, 531: 144, 532: 36, 533: 414, 535: 72, 536: 432, 538: 54, 539: 576,
        541: 84}, "wrong off-pair lifts")
    # Eight orbits on a projected test, then two on the whole domain.
    extra = set()
    for label, names, limit, v, profile in (
            ("off497", {"GreenA": 17, "GreenB": 17}, 8, 541, (362, 403)),
            ("offsum", {"Full392": 18}, 2, 543, (362, 404))):
        tests = mappings(label, names, full, pinned_pair=(16, 17))
        require(len(tests) == limit, "off-pair map count")
        for row in tests:
            group = orbit(row)
            require(len(group) == 36 and not group & extra and size(full, row) == v and
                    all(lifted.get(r) == profile for r in group), "off-pair orbit")
            extra |= group
    reduced = {tuple(e for e in r if e != (16, 17)) for r in rows}
    late = orbit(network("PairLoose", 18, 11)[3]) | orbit(network("Pair541", 18, 11)[3])
    rest = reduced - closed
    require(len(rest & late) == 12 and len(rest & extra) == 72 and not rest - late - extra,
            "uncovered lift with cube count at most 497")
    # Once the cube count is at least 498, a sum below 868 gives at most
    # 369 words on the outside zero pin.
    # Every such row is among the lifts retained by small().
    top = {x for x in full if x >> 15 & 1}
    low = {x for x in full if not (x >> 16 & 1)}
    require(len(top) == 1140 and len(low) == 800, "wrong pin sizes")
    seen = set()
    for row, (a, b) in lifted.items():
        if a > 369 or a <= SMALLER or a+b <= TOTAL or row in closed:
            continue
        u = size(low, row)
        require(u in (a, b), "wrong projection orientation")
        if u <= 369 and u + size(top, row) < 868:
            require(row in extra, "uncovered off-pair sum")
            seen.update(orbit(row))
    require(seen == extra, "incorrect off-pair orbit coverage")
    print("Pin inside a cube. All 3,678 lifts below 498 covered. Sum at least 868.",
          flush=True)
