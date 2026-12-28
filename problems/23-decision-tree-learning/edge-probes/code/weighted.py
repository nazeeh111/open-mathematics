"""An exact grid-recovery example at q = N/2 with overlapping cliques.

Here h=6 is not a prime power. The support has three different weights.
A majority that counts each distinct clique once gives the wrong answer.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import argparse
import json

from uniform import require

H = 6
N = H*H
Q = N//2
PAIRS = tuple(combinations(range(H), 2))


def forms(x, p):
    a, b, c = x
    return a, b, c, (a+b) % p, (a+c) % p, (b+c) % p


def support():
    # The rows use the three coordinates and their three pair sums,
    # in the same order over each of the two prime fields.
    counts = Counter()
    for u, v in product(product(range(2), repeat=3), product(range(3), repeat=3)):
        p = tuple(b+2*t for b, t in zip(forms(u, 2), forms(v, 3)))
        # A second collection cyclically permutes columns 0, 1, 2 in row 0.
        first = (p[0] + 1) % 3 if p[0] < 3 else p[0]
        counts[p] += 1
        counts[(first, *p[1:])] += 2
    return counts


def edges(columns):
    return frozenset((i,j,columns[i]*H + columns[j]) for i,j in PAIRS)


def label(graph, bit):
    """A single fixed Boolean rule. Number pairs and columns from zero.

    Probe successively for edges 0 to 17 between rows 0 and 1. A hit
    before the last probe can be canceled by its partner 18 places
    away. A hit on the final probe cannot be canceled.
    """
    cost = 0
    def query(t):
        nonlocal cost
        cost += 1
        require(cost <= Q, "graph budget")
        return (0,1,t) in graph
    for t in range(Q):
        if query(t):
            value = t == Q-1 or not query(t + Q)
            return bit ^ int(value), cost
    return bit, cost


def trial(bit, weights):
    # Save actual graphs on which membership values are requested.
    # Only this function knows which column tuples witness each request.
    asked = []
    def ask(c, other=None):
        graph = edges(c)
        if other is not None:
            graph = graph | edges(other)
        require(len(graph) >= len(PAIRS) and edges(c) <= graph, "request witness")
        val, cost = label(graph, bit)
        asked.append((val, cost))
        return val

    totals, simple = Counter(), Counter()
    groups = defaultdict(list)
    for c, w in weights.items():
        val = ask(c)
        totals[val] += w
        simple[val] += 1
        groups[val, c[0]*H+c[1]].append(c)
    require(totals[0] == totals[1], "weighted tie")
    require(simple[0] != simple[1], "need weights")
    majority = int(simple[1] > simple[0])
    # This choice of comparisons stresses the distinction between
    # a sensitive singleton and the pivot on the last test.
    first_value = next(v for v in (0,1) if groups[v, 0])
    other_value = 1 - first_value
    lost = 0
    for t in range(Q-1):
        while groups[first_value, t]:
            c = groups[first_value, t][-1]
            d = groups[other_value, t+Q][-1]
            require(ask(c, d) == other_value, "an earlier test loses")
            groups[first_value, t].pop()
            lost += 1
    v = groups[first_value, Q-1][-1]
    for t in range(Q, N):
        while groups[other_value, t]:
            d = groups[other_value, t][-1]
            require(ask(v, d) == first_value, "the pivot survives")
            groups[other_value, t].pop()
    remaining = {a for (a, t), lst in groups.items() if lst}
    require(len(remaining) == 1, "elimination")
    result = 1 - next(iter(remaining))
    # The empty graph is used only for the final independent check.
    require(result == label(frozenset(), bit)[0], "incorrect recovery")
    require(result != majority, "unweighted majority should fail")
    require(len(asked) <= 2*len(weights)-1, "request count")
    return dict(requests=len(asked), largest_cost=max(c for _, c in asked),
                naive=majority, recovered=result, early_losses=lost)


def check():
    w = support()
    total = sum(w.values())
    require(len(w) <= len(PAIRS)*N+1, "support size")
    exposure = Counter()
    for c, weight in w.items():
        require(len(c) == H and all(0 <= u < H for u in c), "grid columns")
        for e in edges(c):
            exposure[e] += weight
    require(len(exposure) == len(PAIRS)*N, "all edges")
    require(all(t*N == total for t in exposure.values()), "equal edge coverage")
    return dict(h=H, q=Q, cliques=len(w), total_weight=total, edges=len(exposure),
                edge_weight=total//N, weights=sorted(Counter(w.values()).items()),
                cases=[trial(b, w) for b in (0,1)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate weighted.json")
    args = parser.parse_args()
    out = json.dumps(check(), indent=2, sort_keys=True) + "\n"
    path = Path(__file__).with_suffix(".json")
    if args.write:
        path.write_text(out, encoding="utf-8")
    require(path.read_text(encoding="utf-8") == out, "saved weighted instance")
    print(out, end="")


if __name__ == "__main__":
    main()
