"""Check the two short endpoint obstructions and an order-independent fragment."""
from pathlib import Path
from projections import read, require

# Positions in the 17-wire reference, one-based. The low insertion shifts them by one.
HIGH = [
    [(2, 3)], [(3, 5)], [(5, 9)], [], [(2, 9)], [(3, 9)], [(4, 9)],
    [(6, 9)], [(7, 9)], [(8, 9)]
]
LOW = [
    [], [(11, 13), (15, 17)], [(5, 9), (11, 15)], [(5, 8), (15, 16)],
    [(5, 15)], [(13, 15)], [(10, 13)], [(10, 12)], [(8, 10)], [(8, 9)]
]


def bound(rows, width, force_one):
    """Upper bounds on the number of inputs sufficient to force the given bit."""
    costs = [1] * (width+1)
    for t, layer in enumerate(rows, 1):
        # Keep the wire itself and allow one arbitrary depth-(t-1) partner.
        nxt = [c + (1 << (t-1)) for c in costs]
        for a, b in layer:
            lo, hi = (a, b) if force_one else (b, a)
            nxt[lo] = costs[a]+costs[b]
            nxt[hi] = min(costs[a], costs[b])
        costs = nxt
    return costs


def subset(small, large):
    require(len(small) == len(large) and
            all(set(row) <= set(big) for row, big in zip(small, large)), "wrong fragment")


def propagate(rows, inputs, force_one):
    """Forget all undesignated outputs after each layer."""
    known = set(inputs)
    for layer in rows:
        new = set()
        for a, b in layer:
            lo, hi = (a, b) if force_one else (b, a)
            if a in known and b in known:
                new.add(lo)
            if a in known or b in known:
                new.add(hi)
        known = new
    return known


def locked(rows):
    # Critical paths of full length are also a direct obstruction to retiming.
    def from_start(profile):
        live = set(sum(profile[0], ()))
        for row in profile[1:]:
            require(all(a in live or b in live for a, b in row), "gap in path")
            live = set(sum(row, ()))
    from_start(rows)
    from_start(rows[::-1])


def main():
    for n in range(2, 17):
        net = [[(i+1, j+1) for i, j in row] for row in read(n)]
        for one in (False, True):
            costs = bound(net, n, one)
            require(all(costs[i] >= (n-i+1 if one else i) for i in range(1, n+1)),
                    "support test rejected a known sorter")

    reference = [[(i+1, j+1) for i, j in row] for row in read(17)]
    subset(HIGH, reference)
    subset(LOW, reference)
    require(sum(map(len, HIGH)) == 9 and sum(map(len, LOW)) == 12, "wrong gate count")
    require(bound(HIGH, 18, True)[9] == 9, "high obstruction failed")
    low_shifted = [[(a+1, b+1) for a, b in row] for row in LOW]
    require(bound(low_shifted, 18, False)[9] == 8, "low obstruction failed")
    union = [set(h) | set(l) for h, l in zip(HIGH, LOW)]
    require(sum(map(len, union)) == 19 and union[-1] == {(8, 9)}, "wrong union")

    file = Path(__file__).with_name("networks") / "fragment.txt"
    frag = [[tuple(map(int, pair.split(","))) for pair in line.split()]
            for line in file.read_text().splitlines()]
    subset(frag, reference)
    locked(frag)
    require(sum(map(len, frag)) == 42, "wrong fragment size")
    ones = set(range(2, 10))
    zeros = set(range(2, 9)) | {10, 11, 12}
    require(10 in propagate(frag, ones, True) and 10 in propagate(frag, zeros, False),
            "joint obstruction failed")
    print("Endpoint obstructions: 9 and 12 gates. Active union: 19. "
          "Locked fragment: 42 gates, terminal forced by 8 ones or 10 zeros.")


if __name__ == "__main__":
    main()
