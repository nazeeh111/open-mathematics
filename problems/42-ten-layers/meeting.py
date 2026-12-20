"""Test the two-layer lemma and its endpoint calculation. Zero sets are bit masks."""
from collections import Counter
from itertools import combinations, product

from projections import matchings, read, require


def step(z, row):
    for i, j in row:
        a, b = 1 << i, 1 << j
        if z & b and not z & a:
            z ^= a | b
    return z


def cuts(n, rows):
    state = [set() for _ in range(n + 1)]
    for z in range(1 << n):
        state[z.bit_count()].add(z)
    result = [state]
    for row in rows:
        require(all(0 <= i < j < n for i, j in row) and
                len(set(sum(row, ()))) == 2 * len(row), "invalid layer")
        state = [{step(z, row) for z in layer} for layer in state]
        result.append(state)
    return result


def check(n, states, stats):
    if any(layer != {(1 << k) - 1} for k, layer in enumerate(states[-1])):
        return
    stats["sorters"] += 1
    for old, after in zip(states, states[2:]):
        separated = [k for k in range(1, n) if after[k] == {(1 << k) - 1}]
        for k, ell in combinations(separated, 2):
            large = 0
            for z in old[ell]:
                large |= ((1 << n) - 1) ^ z
            for i, j in combinations(range(n), 2):
                a, b = 1 << i, 1 << j
                if not any(z & a and not z & b and z ^ (a | b) in old[k]
                           for z in old[k]):
                    continue
                stats["exchanges"] += 1
                together = any(z & a and z & b for z in old[k])
                if large & a and large & b:
                    stats["tested"] += 1
                    require(not together, "two-layer contradiction in a sorter")
                elif together:
                    stats["need rank hypothesis"] += 1


def control():
    stats = Counter()
    rows = list(matchings(list(range(4))))
    require(len(rows) == 10, "four-wire matching count")
    for network in product(rows, repeat=4):
        check(4, cuts(4, network), stats)
    require(stats["sorters"] and stats["tested"] and stats["need rank hypothesis"],
            "ineffective four-wire test")
    print("Four wires, all 10000 schedules", dict(stats), flush=True)
    for n in range(5, 19):
        stats = Counter()
        check(n, cuts(n, read(n)), stats)
        require(stats["sorters"] == 1, "reference does not sort")
        print("Reference", n, dict(stats), flush=True)


def endpoint():
    # Set the old order to 1,...,16. Lay out the interior after the two
    # contacts as Y,old 2,...,old 15,X. Use actual AND and OR gates.
    def test(k, y, x, p, q):
        old = [int(i > k) for i in range(1, 17)]
        y, x = sorted((y, x))
        lo, old[0] = sorted((y, old[0]))
        old[-1], hi = sorted((old[-1], x))
        old[0], old[q-1] = sorted((old[0], old[q-1]))
        old[p-1], old[-1] = sorted((old[p-1], old[-1]))
        return [lo] + old + [hi]

    for q in range(6, 14):
        a, b = test(4, 0, 1, 5, q), test(5, 1, 1, 5, q)
        c = test(3, 0, 0, 5, q)
        require(all(row.count(0) == 5 for row in (a, b, c)), "wrong level")
        require([(i, r, s) for i, (r, s) in enumerate(zip(a, b)) if r != s] ==
                [(1, 0, 1), (5, 1, 0)], "wrong exchange")
        require(c[1] == c[5] == 0, "missing simultaneous zeros")
    for p in range(9, 13):
        for q in range(5, 14):
            if p != q:
                require(test(8, 0, 1, p, q)[p] == 1, "missing large S")
    for p in range(4, 13):
        require(test(9, 1, 1, p, 13)[1] == 1, "missing large L")
    print("Endpoint tests passed", flush=True)


def audit():
    control()
    endpoint()


if __name__ == "__main__":
    audit()
