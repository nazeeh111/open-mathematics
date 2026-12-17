"""When independent first-pair pins miss a two-layer obstruction."""
from itertools import combinations, product
from pathlib import Path

from check import read_network
from controls import run
from ending import finish
from pinlast import restrict
from projections import apply, masks, matchings, read, require, sorts
from suffix import outputs


def layers(*strings):
    """Single digit notation within the examples on six and eight wires."""
    return tuple(tuple((int(i)-1, int(j)-1) for i, j in line.split()) for line in strings)


SIX = layers("12 34 56", "36 45", "13 24 56")
EIGHT = layers("12 34 56 78", "13 25 47 68", "12 38 45 67", "16 24 37 58", "17 28 34 56")
REPAIR = {12: layers("23 45", "12 34 56"),
          52: layers("12 35 46", "23 45"),
          58: layers("36 45", "12 34 56")}
PINS8 = (
    layers("23 45 67", "34 56 78"), layers("12 35 47", "23 45 67"),
    layers("23 45 67", "34 56 78"), layers("12 35 46", "23 45 78"),
    layers("35 46 78", "23 45 67"), layers("23 45 67", "12 34 56"),
    layers("45 67", "12 34 56 78"), layers("12 35 46", "23 45 67"),
)


def is_sorted(y, n):
    return y == (1 << n) - (1 << (n-y.bit_count()))


def pass_word(x, net):
    for row in net:
        x = run(row, x)
    return x


def image(n, prefix):
    """Bit-parallel evaluation on all input words, followed by grouping."""
    groups = {0: (1 << (1 << n))-1}
    for i, column in enumerate(apply(prefix, masks(n))):
        next_groups = {}
        for word, test in groups.items():
            if test & ~column:
                next_groups[word] = test & ~column
            if test & column:
                next_groups[word | (1 << i)] = test & column
        groups = next_groups
    require(sum(v.bit_count() for v in groups.values()) == 1 << n, "bad partition")
    return set(groups)


def compatibility(signals, levels):
    """Loops are allowed. A vertex on a loop can remain idle."""
    def good(y):
        found = False
        for level in levels:
            if found and y & level:
                return False
            if level & ~y:
                found = True
        return True

    return {(i, j) for i, a in enumerate(signals) for j, b in enumerate(signals)
            if i <= j and good(a & b) and good(a | b)}


def covers(n, edges):
    def visit(free):
        if not free:
            return True
        i = min(free)
        return any((i, j) in edges and visit(free-{i, j}) for j in free)
    return visit(set(range(n)))


def intersection_check(n, prefix, levels):
    """Use the original cut labels throughout the intersection."""
    domain = masks(n)
    y = apply(prefix, domain)
    full = compatibility(y, levels)
    common = set(combinations(range(n), 2)) | {(j, j) for j in range(n)}
    for i, bit in product(range(n), (0, 1)):
        pin = domain[i] if bit else ~domain[i]
        edge_set = compatibility(y, [x & pin for x in levels])
        require(covers(n, edge_set), "uncovered single pin")
        common &= edge_set
    require(full == common, "wrong graph intersection")
    return covers(n, full)


def zero_levels(n):
    # Build bitsets of input words by their exact numbers of zeroes.
    levels = [1]
    for i in range(n):
        levels = [(a << (1 << i)) | b for a, b in zip(levels+[0], [0]+levels)]
    return levels


def graph_controls():
    for n in (4, 6):
        levels = zero_levels(n)
        require(sum(levels) == (1 << (1 << n))-1, "incorrect input partition")
        rows = list(matchings(range(n)))
        series = (product(rows, repeat=2) if n == 4 else
                  ((SIX[0], row) for row in rows))
        for prefix in series:
            signals = apply(prefix, masks(n))
            coord = compatibility(signals, levels)
            common = set(combinations(range(n), 2)) | {(j, j) for j in range(n)}
            for i, bit in product(range(n), (0, 1)):
                mask = masks(n)[i]
                pin = mask if bit else ~mask
                local = compatibility(signals, [x & pin for x in levels])
                other = restrict(n, prefix, i, bit)
                require(covers(n, local) == (finish(n-1, outputs(n-1, other))[0] == 0),
                        "pin test disagrees")
                common &= local
            require(common == coord and covers(n, coord) ==
                    (finish(n, outputs(n, prefix))[0] == 0), "two-layer graph")
        require(intersection_check(n, read(n)[:-2], levels), "lost a sorting ending")


def obstruction(order, words, n):
    """Three conflicts at one port with no common partner, allowing any extra ports."""
    critical = [58, 52, 56, 12]
    require(n == len(order), "bad width")
    middle = (n-6)//2 + (1 if n % 4 == 0 else 0)
    require(n >= 6 and n != 8, "use the separate eight-wire test")
    q = ((1 << n)-(1 << (middle+6)))
    actual = [sum(((q | (x << middle)) >> i & 1) << j for i, j in enumerate(order))
              for x in critical]
    require(set(actual) <= words, "missed a critical word")
    wire = order[middle+2]
    choices = set(range(n))
    for a, b in ((0, 1), (0, 3), (2, 3)):
        x, y = actual[a], actual[b]
        require(x.bit_count() > y.bit_count() and not x >> wire & 1 and y >> wire & 1,
                "wrong conflict")
        choices &= {j for j in range(n) if x >> j & 1 and not y >> j & 1}
    require(not choices, "partner not ruled out")


def extreme_groups(parts):
    """Compute both extrema, first pairing all inputs within each even part."""
    groups = []
    row = []
    i = 0
    for n in parts:
        a = [(j, j+1) for j in range(i, i+n, 2)]
        row += a
        groups.append(a)
        i += n
    result = [tuple(row)]
    while max(map(len, groups)) > 1:
        pairs, new = [], []
        for group in groups:
            fresh = []
            for j in range(0, len(group)-1, 2):
                (a, b), (c, d) = group[j:j+2]
                pairs.extend([(a, c), (b, d)])
                fresh.append((a, d))
            if len(group) % 2:
                fresh.append(group[-1])
            new.append(fresh)
        result.append(tuple(pairs))
        groups = new
    return result, [v for small in groups for v in small[0]]


def route(positions, row):
    gates = []
    for i, j in row:
        a, b = sorted((positions[i], positions[j]))
        positions[i], positions[j] = a, b
        gates.append((a, b))
    return tuple(sorted(gates))


def make(n):
    """Concrete witnesses for the even widths from 6 through 18."""
    require(n in range(6, 19, 2), "wrong width")
    if n == 8:
        return EIGHT, layers("67", "12 35 46", "23 45 78"), ()
    c = 2 if n % 4 == 0 else 0
    a = (n-6-c)//2
    left = a+c
    initial, centers = extreme_groups((a+2, a+2, c+2))
    rest = [i for i in range(n) if i not in centers]
    order = rest[:left]+centers+rest[left:]
    core = list(range(left, left+6))
    wing = list(range(left))+list(range(left+6, n))
    auxiliary = read(len(rest)) if rest else ()

    def lift(row, which):
        return tuple((which[i], which[j]) for i, j in row)

    for t in range(max(2, len(auxiliary))):
        row = lift(auxiliary[t], wing) if t < len(auxiliary) else ()
        if t < 2:
            row += lift(SIX[t+1], core)
        initial.append(route(order, row))
    if left:
        # Right to left over high positions, left to right over low ones.
        # A scan takes six ticks and successive scans start two ticks apart.
        grid = [[] for _ in range(2*left+4)]
        for j in range(a):
            for i in range(6):
                grid[2*j+i].append((left+i, n-1-j))
        for j in range(left):
            for i in range(6):
                grid[2*j+i].append((j, left+5-i))
        initial.extend(route(order, row) for row in grid)
    cut = tuple(order)
    final = tuple(route(order, lift(row, core)) for row in layers("34")+REPAIR[52])
    require(order == list(range(n)), "output permutation")
    return tuple(initial), final, cut


def controls():
    # On four wires, close the reachable images under one arbitrary comparator.
    first = tuple(m for m in matchings(range(4)) if len(m) == 2)
    pending = [frozenset(outputs(4, (row,))) for row in first]
    seen = set()
    rows = tuple(matchings(range(4)))
    while pending:
        domain = pending.pop()
        if domain in seen:
            continue
        seen.add(domain)
        require(any(all(is_sorted(pass_word(x, tail), 4) for x in domain)
                    for tail in product(rows, repeat=2)), "four-wire exception")
        for pair in combinations(range(4), 2):
            pending.append(frozenset(run([pair], x) for x in domain))
    require(len(seen) == 23, "wrong four-wire closure")
    print("Four-wire closure", len(seen), flush=True)

    domain = outputs(6, SIX)
    require(domain == {0, 8, 12, 32, 40, 44, 48, 52, 56, 58, 60, 61, 62, 63},
            "six-wire set")
    for missing, tail in REPAIR.items():
        require({x for x in domain if not is_sorted(pass_word(x, tail), 6)} == {missing},
                "core correction")
    for key, source in ((12, 3), (52, 44), (58, 58)):
        pre = {x for x in outputs(6, SIX[:1]) if pass_word(x, SIX[1:]) == key}
        require(pre == {source}, "nonunique critical pair state")
    for x in domain-{12}:
        for kind in (0, 1):
            y = x
            for _ in range(6):
                if kind and y < 63:
                    y |= 1 << ((63 ^ y).bit_length()-1)
                elif not kind and y:
                    y &= y-1
                require(is_sorted(y, 6) or y == 40, "a sweep introduced another fault")
    for i, tail in enumerate(PINS8):
        for x in range(256):
            if x >> i & 1 == i % 2:
                require(is_sorted(pass_word(x, EIGHT+tail), 8), "eight-wire restriction")


def audit():
    controls()
    graph_controls()
    for n in range(6, 19, 2):
        prefix, suffix, order = make(n)
        require(len(prefix[0]) == n//2 and len(suffix) == 3 and sorts(n, prefix+suffix),
                "invalid three-layer repair")
        if n == 18:
            file = Path(__file__).resolve().parent/"networks/pinpairs18.txt"
            saved = tuple(map(tuple, read_network(file, n, 30)))
            require(len(prefix) == 27 and saved == prefix+suffix, "wrong 18-wire file")
        X = image(n, prefix)
        if n >= 10:
            require(len(X) == n+7, "wrong image size")
        require(not intersection_check(n, prefix, zero_levels(n)), "joint test should fail")
        if n != 8:
            obstruction(order, X, n)
        else:
            for i, pair in ((3, {4}), (4, {2})):
                possible = set(range(n))
                for x, y in product(X, repeat=2):
                    if x.bit_count() > y.bit_count() and not x >> i & 1 and y >> i & 1:
                        possible &= {j for j in range(n) if x >> j & 1 and not y >> j & 1}
                require(possible == pair, "wrong eight-wire conflict")
        require(finish(n, X)[0] > 0, "unrestricted two-layer repair")
        for j in range(n):
            for b in (0, 1):
                q = restrict(n, prefix, j, b)
                value, repair = finish(n-1, image(n-1, q))
                require(value == 0 and sorts(n-1, q+repair), "pin failed")
        print(n, "wires, depth", len(prefix), "passed", 2*n, "pins,", len(X), "words",
              flush=True)


if __name__ == "__main__":
    audit()
