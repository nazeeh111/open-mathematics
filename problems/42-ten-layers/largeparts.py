"""Independent factors of widths seven and eight at the fourth cut."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import subprocess
import tempfile

from componentcuts import rebuild
from components import shape
from covers import image_after
from factors import choices as first_choices, grouped, partitions
from projections import matchings, require
from suffix import Formula, chain, relabel, window


ROOT = Path(__file__).resolve().parent
EXTRA = {7: ((104, 108), (80, 122)), 8: ((208, 244), (160, 232))}


def choices(n):
    if n <= 6:
        return first_choices(n)
    return tuple(set(shape(n, "")) | set(v) for v in EXTRA[n])


def dual(n, X):
    return {((1 << n)-1) ^ int(f"{x:0{n}b}"[::-1], 2) for x in X}


def placements(n, X):
    """Assign the next zero along a maximal chain."""
    top = (1 << n)-1

    def rec(x, order):
        if not x:
            yield order
        else:
            for j in range(n):
                if x >> j & 1 and x ^ (1 << j) in X:
                    yield from rec(x ^ (1 << j), order+(j,))
    yield from rec(top, ())


def match(n, X):
    """Every inclusion is tested directly, without assuming uniqueness."""
    found = set()
    tests = choices(n)
    for order in placements(n, X):
        Y = relabel(X, order)
        for j, V in enumerate(tests):
            if V <= Y:
                found.add(j)
        if len(found) == len(tests):
            break
    return found


def templates(binary):
    for n, expected in ((7, 15), (8, 17)):
        groups = rebuild(binary, n, 4)
        require(len(groups) == expected, "unexpected number of factors")
        seen = set()
        for X in groups:
            for T in (X, dual(n, X)):
                seen.add(frozenset(T))
        totals = [0, 0]
        for T in seen:
            possible = match(n, T)
            require(possible, "no template for an oriented factor")
            for j in possible:
                totals[j] += 1
        require(len(seen) == 30 and totals == {7: [26, 14], 8: [26, 17]}[n],
                "unexpected coverage of oriented factors")
        print("Width", n, "oriented factors", len(seen), "cover counts", totals, flush=True)


DOUBLE = tuple(combinations_with_replacement(range(2), 2))
CASES = {
    **{f"SevenPair{i}{j}": ((4, 7, 7), (0, i, j), 0) for i, j in DOUBLE},
    **{f"EightPair{i}{j}": ((1, 8, 8), (0, i, j), 1) for i, j in DOUBLE},
}


def make(parts, code):
    words, shift = {0}, 0
    for n, index in zip(parts, code, strict=True):
        words = {x | (y << shift) for x in words for y in choices(n)[index]}
        shift += n
    return words


def instance(name):
    if name in GROUPS:
        return joint(GROUPS[name])
    parts, code, condition = CASES[name]
    n = sum(parts)
    words = make(parts, code)
    order = chain(words, n)
    domain = relabel(words, order)
    f = Formula(n, 6)
    for x in sorted(domain, key=lambda x: (window(x, n)[1]-window(x, n)[0], x)):
        f.add_word(x)
    if condition:
        require(parts == (1, 8, 8), "contact requires an independent singleton")
        i = order.index(0)
        f.add(*(f.edge(0, i, order.index(j)) for j in range(1, n)))
    return f, order, len(domain)


# All choices of test in each part. Two equal parts may be exchanged.
GROUPS = {"Together378": (3, 7, 8), "Together468": (4, 6, 8),
          "Together558": (5, 5, 8), "Together567": (5, 6, 7)}
# Grouping can leave two further triples when the first matching is imperfect.
# Only the following eight cases are used for clausal exclusions.
NAMES = tuple(CASES) + ("Together378", "Together468")


def options(parts):
    return [v for v in product(*(range(len(choices(n))) for n in parts))
            if all(parts[i] != parts[i+1] or v[i] <= v[i+1] for i in range(len(parts)-1))]


def crossing(f, order, parts):
    """Cross each part. A sole crossing cannot touch either local extreme."""
    labels = []
    extremes = set()
    for i, n in enumerate(parts):
        extremes.update((len(labels), len(labels)+n-1))
        labels.extend([i]*n)
    require(len(labels) == f.n, "partition size")
    for k in range(len(parts)):
        edges = [(f.edge(0, i, j), x in extremes or y in extremes)
                 for i, x in enumerate(order) for j, y in enumerate(order)
                 if labels[x] == k and labels[y] != k]
        f.add(*(g for g, _ in edges))
        for g, end in edges:
            if end:
                f.add(-g, *(h for h, _ in edges if h != g))


def allowed(f, order, parts, labels, tables):
    """On the selected test omit inert first gates and fill indicated free pairs."""
    left, right = [], []
    p = 0
    for n in parts:
        left.append(order.index(p))
        p += n
        right.append(order.index(p-1))
    for flag, domain in zip(labels, tables, strict=True):
        for i, j in combinations(range(f.n), 2):
            if not any(x >> order[i] & 1 and not (x >> order[j] & 1) for x in domain):
                f.add(-flag, -f.edge(0, i, j))
        for a, i in enumerate(left):
            for b, j in enumerate(right):
                if a == b or i >= j:
                    continue
                if image_after(domain, ((order[i], order[j]),)) <= domain:
                    f.add(-flag, *f.incident[0, i], *f.incident[0, j])


def joint(parts):
    """One active product suffices, all products share a choice of coordinates."""
    tables = [make(parts, v) for v in options(parts)]
    n = sum(parts)
    union = set.union(*tables)
    order = chain(set.intersection(*tables), n)
    universe = relabel(union, order)
    domains = [relabel(s, order) for s in tables]
    f = Formula(n, 6)
    crossing(f, order, parts)
    labels = [f.var() for _ in tables]
    f.add(*labels)
    shared = {}
    for x in sorted(universe, key=lambda x: (window(x, n)[1]-window(x, n)[0], x)):
        which = tuple(i for i, s in enumerate(domains) if x in s)
        require(which, "word has no domain")
        if len(which) == len(tables):
            f.add_word(x)
            continue
        if which not in shared:
            gate = shared[which] = f.var()
            for i in which:
                f.add(-labels[i], gate)
        at = len(f.clauses)
        f.add_word(x)
        for j in range(at, len(f.clauses)):
            f.clauses[j] = (-shared[which], *f.clauses[j])
    if parts == (4, 6, 8):
        allowed(f, order, parts, labels, tables)
    return f, order, len(universe)


def controls():
    for parts, reference in (((2, 2, 2), 8), ((2, 3, 3), 116)):
        n = sum(parts)
        sections = []
        for k in parts:
            a = sum(map(len, sections))
            sections.append(set(range(a, a+k)))
        ends = {x for block in sections for x in (min(block), max(block))}
        f = Formula(n, 4)
        old = len(f.clauses)
        reverse = tuple(reversed(range(n)))
        crossing(f, reverse, parts)
        test = f.clauses[old:]
        sample = make(parts, (0, 0, 0))
        order = chain(sample, n)
        before = relabel(sample, order)
        old = len(f.clauses)
        allowed(f, order, parts, [1], [sample])

        def check(clauses, row):
            yes = {1} | {f.edge(0, i, j) for i, j in row}
            return all(any((g > 0) == (abs(g) in yes) for g in c) for c in clauses)

        number = 0
        for row in matchings(range(n)):
            ok = True
            for block in sections:
                chosen = [{reverse[i], reverse[j]} for i, j in row
                          if (reverse[i] in block) != (reverse[j] in block)]
                if not chosen or len(chosen) == 1 and ends & chosen[0]:
                    ok = False
            require(check(test, row) == ok, "crossing control")
            number += ok
            # Direct normalization without consulting the clauses.
            fresh = [e for e in row if image_after(before, (e,)) != before]
            used = {j for e in fresh for j in e}
            for a, first in enumerate(sections):
                for b, second in enumerate(sections):
                    i, j = order.index(min(first)), order.index(max(second))
                    if a != b and i < j and i not in used and j not in used:
                        if image_after(before, ((i, j),)) <= before:
                            fresh.append((i, j))
                            used.update((i, j))
            require(check(f.clauses[old:], fresh), "normalization control")
            require(image_after(before, fresh) <= image_after(before, row), "lost containment")
        require(number == reference, "wrong number of crossing matchings")
        print(parts, number, "crossing matchings and normalization checked", flush=True)


def classification():
    prior = (6, 6, 6)
    needed = {prior, (2, 8, 8), (4, 7, 7), *GROUPS.values()}
    actual = {grouped(t, 8) for t in partitions(18, 8)}
    require(needed == actual, "missing partition")
    even = {grouped(t, 8) for t in partitions(18, 8) if all(k % 2 == 0 for k in t)}
    require(even == {prior, (2, 8, 8), (4, 6, 8)}, "wrong even partitions")
    require([len(options(t)) for t in GROUPS.values()] == [4, 4, 6, 8], "product counts")
    print("Grouped partitions", sorted(actual), flush=True)


def audit():
    controls()
    classification()
    storage = ROOT/".build"
    storage.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=storage, prefix="factor-", delete=False) as tmp:
        binary = Path(tmp.name)
    try:
        subprocess.run(["c++", "-std=c++17", "-O3", str(ROOT/"shortprefix.cpp"),
                        "-o", str(binary)], check=True)
        templates(binary)
    finally:
        binary.unlink(missing_ok=True)


if __name__ == "__main__":
    audit()
