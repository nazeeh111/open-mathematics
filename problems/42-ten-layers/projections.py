"""Small controls for endpoint deletion, reorientation and single-wire insertion."""
from functools import lru_cache
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(n):
    return tuple(tuple(tuple(int(x)-1 for x in edge.split(","))
                       for edge in line.split())
                 for line in (HERE / f"networks/{n}.txt").read_text().splitlines())


@lru_cache(None)
def masks(n):
    # Bit x of entry i is bit i of x, for all words x.
    all_words = (1 << (1 << n))-1
    return tuple(all_words // ((1 << (1 << i))+1) << (1 << i)
                 for i in range(n))


def apply(rows, wires):
    y = list(wires)
    for row in rows:
        for i, j in row:
            y[i], y[j] = y[i] & y[j], y[i] | y[j]
    return y


def errors(wires):
    fail = 0
    for a, b in zip(wires, wires[1:]):
        fail |= a & ~b
    return fail


def sorts(n, p):
    for row in p:
        require(all(0 <= a < b < n for a, b in row) and
                len(set(sum(row, ()))) == 2*len(row), "illegal matching")
    return not errors(apply(p, masks(n)))


def drop(p, k):
    return tuple(tuple((a-(a > k), b-(b > k)) for a, b in row if k not in (a, b))
                 for row in p)


def mark(p, n, pair):
    """Place a specified first comparator at the endpoints and untangle."""
    i, j = pair
    others = iter(range(1, n-1))
    pos = [0 if k == i else n-1 if k == j else next(others) for k in range(n)]
    out = []
    for row in p:
        layer = []
        for a, b in row:
            if pos[a] > pos[b]:
                pos[a], pos[b] = pos[b], pos[a]
            layer.append((pos[a], pos[b]))
        out.append(tuple(sorted(layer)))
    require(pos == list(range(n)), "unexpected output permutation")
    return tuple(out)


def matchings(available):
    if not available:
        yield ()
        return
    i, *rest = available
    yield from matchings(rest)
    for j in rest:
        for m in matchings([x for x in rest if x != j]):
            yield ((i, j),) + m


def dual(p, n):
    return tuple(tuple(sorted((n-1-b, n-1-a) for a, b in row)) for row in p)


def insert(p, n, choices):
    return tuple(row if j == -1 else row + ((j, n),) for row, j in zip(p, choices))


def free(row, n):
    return tuple(j for j in range(n) if all(j not in ab for ab in row))


def options(p, n):
    return tuple((-1,) + free(row, n) for row in p)


def first_hit(p, n):
    """All extensions of an n-sorter by a new maximum wire.

    A one in the extra input never changes anything. On the zero slice,
    branch on a chosen idle partner. At the first one encountered, check
    the rest of the original network after deleting that one. Its suffix
    may no longer sort. The new wire stays one from then on.
    """
    require(sorts(n, p), "base must sort")
    rows = options(p, n)
    failures = {}
    original = [masks(n)]
    for t, row in enumerate(p):
        x = apply([row], original[-1])
        original.append(x)
        for j in rows[t][1:]:
            forced = x[:]
            forced[j] = 0
            failures[t, j] = errors(apply(p[t+1:], forced)) & x[j]

    def go(t, todo, choices):
        if t == len(p):
            if todo == 0:
                yield choices
            return
        for j in rows[t]:
            if j < 0:
                yield from go(t+1, todo, choices + (j,))
            elif not (failures[t, j] & todo):
                yield from go(t+1, todo & ~original[t][j], choices + (j,))

    # The all-zero old input requires no hit.
    yield from go(0, (1 << (1 << n))-2, ())


def small():
    # Unrestricted layers on four wires, including all idle patterns.
    layers = list(matchings(range(4)))
    tested = successful = projections = 0
    for network in product(layers, repeat=3):
        good = sorts(4, network)
        if (0, 3) in network[0]:
            tested += 1
            require(good == (sorts(3, drop(network, 0)) and
                             sorts(3, drop(network, 3))), "projection mismatch")
        if good:
            successful += 1
            for pair in network[0]:
                require(sorts(4, mark(network, 4, pair)), "marking failed")
                projections += 1
    require(len(layers) == 10 and tested == 200 and successful > 0, "incomplete controls")
    # Two correct projections without the marked comparator can miss 110.
    bad = (((0, 1),), ((1, 2),))
    require(not sorts(3, bad) and sorts(2, drop(bad, 0)) and
            sorts(2, drop(bad, 2)), "negative control failed")
    print(f"4 wires: {len(layers)**3} schedules, {successful} sorters, "
          f"{tested} marked cases, {projections} successful markings")
    count = 0
    for n in [4, 6, 8, 10, 12, 14, 16]:
        p = read(n)
        require(sorts(n, p), f"bad control {n}")
        for edge in p[0]:
            q = mark(p, n, edge)
            left, right = drop(q, 0), drop(q, n-1)
            require(sorts(n, q) and sorts(n-1, left) and sorts(n-1, right)
                    and drop(left, n-2) == drop(right, 0), f"bad pair {n}")
            count += 1
            if n <= 8:
                actual = {choices for choices in product(*options(right, n-1))
                          if sorts(n, insert(right, n-1, choices))}
                require(actual and actual == set(first_hit(right, n-1)), "insertion mismatch")
    print(f"4..16 even: {count} marked pairs on published optimal-depth sorters")


def large():
    p = read(17)
    for label, base in (("high", p), ("low", dual(p, 17))):
        extensions = list(first_hit(base, 17))
        slots = options(base, 17)
        total = 1
        for row in slots:
            total *= len(row)
        print(f"17 -> 18: add {label}, {len(extensions)} of {total} extensions sort")
        require(not extensions, "candidate discovered, check independently")
    top = read(18)
    for e in top[0]:
        q = mark(top, 18, e)
        require(sorts(18, q) and sorts(17, drop(q, 0)) and sorts(17, drop(q, 17)),
                "18-wire positive control")
    print("18 wires: 9 pairs marked, both projections sort in every case")


if __name__ == "__main__":
    small()
    large()
