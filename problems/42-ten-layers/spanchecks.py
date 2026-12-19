"""Small exhaustive tests for the two-certificate argument."""
from itertools import permutations, product
from projections import apply, masks, matchings, read, require, sorts
from transfer import network
from selection import instance as select


def interval(n, bitset):
    values = bitset.to_bytes(((1 << n)+7)//8, "little")
    low = ones = n+1
    for x in range(1 << n):
        if values[x >> 3] & (1 << (x & 7)):
            ones = min(ones, x.bit_count())
        else:
            low = min(low, n-x.bit_count())
    return low, n+1-ones


def channel_tests(n, steps):
    records = separate = tight = 0
    initial = masks(n)
    for layers in product(matchings(range(n)), repeat=steps):
        before = apply(layers[:-1], list(initial))
        end = apply(layers[-1:], list(before))
        attained = [set() for _ in range(n)]
        for a in permutations(range(1, n+1)):
            p = list(a)
            for row in layers:
                for i, j in row:
                    if p[i] > p[j]:
                        p[i], p[j] = p[j], p[i]
            for r, v in enumerate(p):
                attained[r].add(v)
        for r, f in enumerate(end):
            parents = next((edge for edge in layers[-1] if r in edge), (r,))
            a, b = interval(n, f)
            require(attained[r] == set(range(a, b+1)), "rank interval")
            for z in range(1 << n):
                if f >> (((1 << n)-1) ^ z) & 1:
                    continue
                for o in range(1 << n):
                    if not (f >> o & 1):
                        continue
                    inter = z & o
                    require(inter, "disjoint certificates")
                    if inter.bit_count() != 2:
                        continue
                    records += 1
                    for x in (inter & -inter, inter ^ (inter & -inter)):
                        y = inter ^ x
                        root = o ^ x
                        free = ((1 << n)-1) ^ (z | o)
                        domain = [root | v for v in range(1 << n) if not v & ~free]
                        select = sum(1 << t for t in domain)
                        require(any(not ((f ^ before[j]) & select) for j in parents),
                                "no predecessor on mixed restriction")
                        lo = min(((t & free).bit_count() if f >> t & 1
                                  else (free & ~t).bit_count()) for t in domain)
                        require(lo <= 1 << ((steps-1)//2), "mixed forcing bound")
                        tight += lo == 1 << ((steps-1)//2)
                        separate += lo > 0
    expected = {(3, 2): (252, 12, 12), (4, 3): (80640, 10944, 0)}
    require((records, separate, tight) == expected[n, steps], "wrong control counts")
    print(n, steps, records, separate, tight, flush=True)


def extremal():
    # On the other sixteen inputs form a maximum of four minima.
    old = tuple((i, i+1) for i in range(2, 18, 2))
    q = (((0, 1),)+old, tuple((i, i+2) for i in range(2, 18, 4)),
         ((2, 6), (10, 14)), ((6, 14),), ((1, 14),), ((0, 1),))
    src = masks(18)
    h = 0
    for i in range(2, 18, 4):
        h |= src[i] & src[i+1] & src[i+2] & src[i+3]
    value = apply(q, src)[1]
    require(value == (src[0] & src[1]) | ((src[0] | src[1]) & h), "wrong median")
    require(interval(18, value) == (2, 17), "wrong range of the prefix")
    require(interval(18, h) == (4, 15), "wrong forcing costs")
    print("The six-layer prefix realizes the two-input bound", flush=True)


def instance():
    return select(rank=3, n=11, depth=6)


def small_selectors():
    for n in (10, 11, 12):
        for rank in (2, 3):
            depth = 6 + int(rank == 3 and n > 10)
            q = network(f"select{n}-{rank}", n, depth)
            for x in range(1 << n):
                result = apply(q, [(x >> j) & 1 for j in range(n)])
                require(result[rank-1] == (n-x.bit_count() < rank), "wrong rank")
            print(n, "rank", rank, "selected in", depth, "layers", flush=True)


def audit():
    small_selectors()
    channel_tests(3, 2)
    channel_tests(4, 3)
    extremal()
    for n, q in [(16, network("size16", 16, 10)), (16, read(16)+((),)),
                 (12, network("late7", 12, 10)), (12, network("late12", 12, 10)),
                 (17, read(17))]:
        require(len(q) == 10 and sorts(n, q), "reference sorter")
        spans = [interval(n, b) for b in apply(q[:6], masks(n))]
        require(all(r-l < 14 for l, r in spans), "four-layer rank range")
        print(n, "largest number of ranks", max(r-l+1 for l, r in spans), flush=True)


if __name__ == "__main__":
    audit()
