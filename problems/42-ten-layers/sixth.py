"""Which disconnected 16-wire cuts at time six can be projections?"""
from itertools import product

from components import shape
from intervals import mirror_merge
from merging import build
from pinlast import restrict
from projections import apply, matchings, read, require, sorts


def split_tests():
    for a in range(1, 9):
        b = 16-a
        if a == 8:
            levels = range(1, 5)
        else:
            r = (b+1)//2
            levels = sorted({min(j, b-j) for j in (r-1, r)})
            require(0 <= r-5 <= b-9, "cannot restrict to median of nine")
        for j in levels:
            yield f"Divided{a}-{j}", (a, j)


SPLIT = dict(split_tests())
TAP = {f"Contact{c}-{p}": (c, p) for c, p in ((4, 5), (5, 6), (5, 7), (5, 8))}
CASES = tuple(SPLIT) + tuple(TAP)


def block(m, i):
    """The word with exactly i initial zeroes."""
    return (1 << m)-(1 << i)


def rectangle(m, c, p, minimum):
    require(1 <= c < p <= m and 0 <= minimum <= m, "bad rectangle")
    extra = block(m, c-1) ^ (1 << (p-1))
    X = {block(m, i) | (block(m, j) << m) for i, j in product(range(m+1), repeat=2)}
    X.update(extra | (block(m, j) << m) for j in range(minimum, m+1))
    require(len(X) == (m+1)**2+m-minimum+1, "bad test size")
    return X


def domain(name):
    if name in SPLIT:
        a, j = SPLIT[name]
        return {x | (y << a) for x in shape(a, "") for y in shape(16-a, f"S{j}")}
    c, p = TAP[name]
    return rectangle(8, c, p, 4)


def instance(name):
    return build(16, 4, domain(name))


def connected(n, net):
    R = {0}
    while True:
        more = {i for row in net for e in row if R.intersection(e) for i in e}
        if more <= R:
            return len(R) == n
        R.update(more)


def controls():
    # Test the low-probe condition against full assignments on four plus one.
    # The two disjoint pairs may evolve internally at any time.
    first = tuple(row for row in matchings(range(5))
                  if all(j == 4 or i//2 == j//2 for i, j in row))
    for net in product(first, repeat=3):
        need = []
        for start in (0, 2):
            choices = []
            for x in product((0, 1), repeat=2):
                a = [0]*5
                a[start:start+2] = x
                if not apply(net, a)[4]:
                    choices.append(x.count(0))
            need.append(min(choices))
        counts = set()
        for bits in product((0, 1), repeat=4):
            out = apply(net, bits+(0,))
            if not out[4]:
                counts.add((bits[:2].count(0), bits[2:].count(0)))
                require(out[:4] == apply(net, bits+(1,))[:4], "a missed contact changed a group")
        require(counts == set(product(range(need[0], 3), range(need[1], 3))),
                "threshold rule failed")
    # Brute force all two-layer endings on four wires, including idles.
    for X, expected in (({x | y << 2 for x in shape(2, "") for y in shape(2, "")}, True),
                        (rectangle(2, 1, 2, 1), False)):
        rows = tuple(matchings(range(4)))
        direct = any(all(apply(q, [(x >> i) & 1 for i in range(4)]) ==
                         sorted((x >> i) & 1 for i in range(4)) for x in X)
                     for q in product(rows, repeat=2))
        require(direct == expected, "width-four contact control")
    for h in (2, 3, 4):
        k = 1 << (h-1)
        opening = tuple(row+tuple((i+k, j+k) for i, j in row) for row in read(k))
        net = opening+mirror_merge(h)[-h:]
        require(not connected(2*k, opening) and sorts(2*k, net), "sharp merger")
        if k == 8:
            require(len(net) == 10, "depth of two sorted eights")
    print("Contact, rectangle and merger controls passed", flush=True)


def audit():
    controls()
    require(len(SPLIT) == 14 and len(TAP) == 4, "split coverage")
    for n in (17, 18):
        net = read(n)
        for i, b in product(range(n), (0, 1)):
            sub = restrict(n, net, i, b)
            if n == 17:
                require(connected(16, sub[:6]), "disconnected projected core")
            else:
                require(sorts(17, sub), "bad upper-bound restriction")
    print("14 split tests, four contact tests, 34 projected 17-wire checks", flush=True)


if __name__ == "__main__":
    audit()
