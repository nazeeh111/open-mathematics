"""Adverse and positive controls for the suffix constraints. No SAT solver needed."""
from itertools import product
from projections import apply, errors, masks, matchings, read, require, sorts


def prune(n, net):
    a = masks(n)
    out = []
    for row in net:
        retained = tuple((i, j) for i, j in row if a[i] & ~a[j])
        out.append(retained)
        a = apply([row], a)
    require(not errors(a), "pruning a non-sorter")
    return tuple(out)


def audit(n, net):
    """R is structural reachability. lo and hi follow only min or only max."""
    net = prune(n, net)
    reach = [{i} for i in range(n)]
    lo, hi = list(range(n)), list(range(n))
    for h, row in enumerate(reversed(net), 1):
        for i, j in row:
            require(lo[j] <= hi[i]+1, "separated children")
            require(j-i < 2**h, "comparator too long")
            u = reach[i] | reach[j]
            require(len(u) == max(u)-min(u)+1, "gap in output cone")
            reach[i] = reach[j] = u
            lo[j], hi[i] = lo[i], hi[j]
        for i in range(n):
            require(lo[i] <= i <= hi[i] and hi[i]-lo[i] < 2**h, "bad endpoints")
    return net


def mirror_merge(h):
    """Sort 2^h wires. Merge two sorted halves by opposing ranks, then bitonic merges."""
    n = 1 << h
    if n == 2:
        return (((0, 1),),)
    m = n//2
    result = [row + tuple((i+m, j+m) for i, j in row) for row in mirror_merge(h-1)]
    result.append(tuple((i, n-1-i) for i in range(m)))
    for t in reversed(range(h-1)):
        s = 1 << t
        result.append(tuple((i, i+s) for i in range(n) if not (i & s)))
    return tuple(result)


def main():
    count = 0
    for n, d in ((3, 4), (4, 4), (5, 4)):
        for net in product(matchings(range(n)), repeat=d):
            if not errors(apply(net, masks(n))):
                audit(n, net)
                count += 1
    print(f"Exhaustive depth-four interval controls: {count} sorting schedules")
    for h in range(1, 5):
        n = 2**h
        net = audit(n, mirror_merge(h))
        require((0, n-1) in net[-h], "lost extremal comparison")
    # A redundant long edge can skip interior ranks, even at the last layer.
    full = read(4) + (((0, 3),),)
    require(sorts(4, full) and not prune(4, full)[-1], "failed redundancy control")
    for n in range(2, 19):
        audit(n, read(n))
    print("Sharp span examples at h = 1..4 and all reference networks passed")


if __name__ == "__main__":
    main()
