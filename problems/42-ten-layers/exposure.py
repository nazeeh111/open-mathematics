"""Restrict two layers by keeping one arbitrary output per first pair."""
from collections import Counter
from itertools import product
from filters import network, representatives
from projections import free, require


def profiles(n, first, second):
    """Count the retained gates for every choice of the live ports.

    If the live port is a maximum, the other port is a fixed zero.
    The lone raw input at odd width is always live.
    """
    raw = sum(1 << i for i in free(first, n))
    flags = tuple((1 << i, 1 << j) for i, j in first)
    masks = tuple((1 << i) | (1 << j) for i, j in second)
    best = [len(second)+1] * (len(first)+1)
    for choice in product((0, 1), repeat=len(first)):
        z = sum(choice)
        if not best[z]:
            continue
        live = raw + sum(p[b] for p, b in zip(flags, choice))
        best[z] = min(best[z], sum(live & edge == edge for edge in masks))
    return best


def audit():
    for n in (9, 10, 17, 18):
        counts = Counter()
        m = (n+1)//2
        for key in representatives(n)[1]:
            first, second = network(key)
            costs = profiles(n, first, second)
            require(len(first) == n//2 and min(costs) == 0, "no proper coloring")
            for k in range((n//2)//2, (n//2+1)//2+1):
                require(costs[k] <= 1, "too many surviving gates at balance")
            if m == 9:
                for r in range(8, n-6):
                    full = any(c == 0 and 4 <= r-z <= 6 for z, c in enumerate(costs))
                    sparse = costs[r-5] <= 1
                    require(full or sparse, f"missing projection {key} at rank {r}")
                    counts["zero gates" if full else "one gate"] += 1
        if counts:
            print(f"{n} wires, successful central rank tests by projection: {dict(counts)}")


if __name__ == "__main__":
    audit()
