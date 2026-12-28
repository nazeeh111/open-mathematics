"""Check the edge threshold independently of the cover construction.

For h=2 a Boolean label is a truth table on four edge-absence bits.
Generate the *whole* class of adaptive readers of each depth.  Their
root probes can have two different continuation trees.  Independently
reconstruct each achievable table using only its low-weight entries.
"""
from functools import lru_cache
from itertools import combinations, product


def check(ok, step):
    if not ok:
        raise ValueError(step)


@lru_cache(None)
def readers(bits, depth):
    """All functions of these bits with deterministic query depth <= depth."""
    if not bits or not depth:
        return {0, 0xffff}
    result = set()
    for e in bits:
        tail = readers(tuple(i for i in bits if i != e), depth - 1)
        keep = sum(1 << t for t in range(16) if (t >> e) & 1)
        for left in tail:
            for right in tail:
                result.add((left & (keep ^ 0xffff)) | (right & keep))
    return result


def subsets(t):
    u = t
    yield u
    while u:
        u = (u-1) & t
        yield u


def transform(table):
    """One simultaneous binary subset sum per edge. This is its own inverse."""
    for e in range(4):
        shift = 1 << e
        mask = sum(1 << i for i in range(16) if (i & shift) == 0)
        table ^= (table & mask) << shift
    return table


def small():
    record = []
    bits = tuple(range(4))
    for q in range(5):
        admitted = readers(bits, q)
        keep = sum(1 << u for u in range(16) if bin(u).count("1") <= q)
        # For q<4 this does not consult the no graph, mask 15.
        check(q == 4 or keep < 1 << 15, "no graph in the sample")
        for t in admitted:
            coeff = transform(t & keep) & keep
            check(transform(coeff) == t, ("interpolation", q, t))
        record.append(len(admitted))
    spike = 1 << 15
    check(record[-1] == 65536 and spike not in readers(bits, 3)
          and spike in readers(bits, 4), "threshold")
    check(transform(spike) == spike and transform(spike & 0x7fff) == 0, "lost coefficient")
    # Branch on bit 0. Inspect bit 1 on one side and bit 2 on the other.
    mux = sum(((x >> (1 if x & 1 else 2)) & 1) << x for x in range(16))
    check(mux in readers(bits, 2) and mux not in readers(bits, 1), "adaptive example")
    check(all(any(((mux >> x) ^ (mux >> (x ^ (1 << j)))) & 1 for x in range(16))
              for j in range(3)), "three essential bits")
    for v in range(16):
        check(set(subsets(v)) == {j for j in range(16) if (j & v) == j}, "subset enumeration")
    for t in (0, spike, mux, 0x936a):
        slow = sum((sum((t >> u) & 1 for u in subsets(v)) % 2) << v for v in range(16))
        check(transform(t) == slow, "binary sums")
    return dict(by_depth=record, mux=mux, spike=spike)


def affine(h):
    """For h=4 use x^2+x+1. Other listed fields have prime order."""
    def value(a, i, b):
        if h != 4:
            return (a*i+b) % h
        a_times_x = (a << 1) ^ (7 if a & 2 else 0)
        return b ^ (a if i & 1 else 0) ^ (a_times_x if i & 2 else 0)

    rows = range(h)
    covered = set()
    for a, b in product(rows, repeat=2):
        clique = {(i, j, value(a, i, b), value(a, j, b))
                  for i, j in combinations(rows, 2)}
        check(covered.isdisjoint(clique), "repair overlap")
        covered.update(clique)
    want = {(i, j, u, v) for i, j in combinations(rows, 2) for u, v in product(rows, repeat=2)}
    check(covered == want, "missing edge")
    return [h, h*h, len(covered)]


def dense():
    # Independent of the affine construction. Each edge eliminates three
    # of the 27 candidate cliques, so eight cannot eliminate all of them.
    choices = list(product(range(3), repeat=3))
    removed = {}
    for i, j in combinations(range(3), 2):
        for u, v in product(range(3), repeat=2):
            removed[i, j, u, v] = sum(1 << k for k, w in enumerate(choices)
                                       if w[i] == u and w[j] == v)
    check(set(bin(t).count("1") for t in removed.values()) == {3}, "edge frequency")
    check(sum(removed[0, 1, u, v] for u, v in product(range(3), repeat=2))
          == (1 << len(choices))-1, "nine-edge obstruction")
    check(8*3 < len(choices), "eight-edge protection")
    return [len(choices), len(removed), 3]


def run():
    return dict(readers=small(), density=dense(), repairs=[affine(h) for h in (2, 3, 4, 5, 7)])


if __name__ == "__main__":
    print(run())
