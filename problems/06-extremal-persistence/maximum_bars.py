#!/usr/bin/env python3
"""Check the two variants and the maximum-bar upper-bound arithmetic."""
import json
from pathlib import Path
from search_verify import betti_sequence


def births(order):
    # A free edge births a bar precisely when its endpoints are already
    # connected. All other free edges merge two components.
    graph = {v: set() for v in range(1, 13)}
    free = []
    bars = []
    for step, (a, b) in enumerate(order, 1):
        assert a < b and b not in graph[a]
        if not (graph[a] & graph[b]):
            free.append((a, b))
            seen = {a}
            todo = [a]
            while todo:
                for x in graph[todo.pop()] - seen:
                    todo.append(x)
                    seen.add(x)
            if b in seen:
                bars.append(step)
        graph[a].add(b)
        graph[b].add(a)
    assert len(order) == 66 and len(free) == len(bars) + 11
    return set(free), bars


def main():
    data = json.loads(Path(__file__).with_name("filtrations.json").read_text())
    balanced = list(map(tuple, data["K_6,6"]["edges"]))
    other = list(map(tuple, data["K_5,7"]["edges"]))
    free, times = births(balanced)
    assert len(times) == 25 and len(births(other)[1]) == 24
    swap = balanced[:]
    assert swap[35:37] == [(11, 12), (1, 3)]
    swap[35], swap[36] = swap[36], swap[35]
    assert {(1, 2), (1, 3), (2, 3)} <= set(swap[:36])
    assert births(swap)[0] == free
    trace = betti_sequence(12, swap)
    assert trace[34:38] == [24, 19, 20, 15] and sum(trace) == 513
    print("Maximum bars with a triangle at step 36: 25 bars, total 513.")
    tie = [(1, 2), (3, 4), (2, 3), (1, 4)] + balanced[4:]
    assert not (set(tie[0]) & set(tie[1])) and set(balanced[0]) & set(balanced[1])
    assert births(tie)[0] == free
    assert betti_sequence(12, tie) == data["K_6,6"]["betti_1"]
    print("Different graph at step two: 25 bars, total 519.")

    prefix = sum(m - min(r for r in range(12) if (r+1)**2 >= 4*m)
                 for m in range(1, 37))
    f = [max(c-1 for c in range(1, 7) if (7-c)*(6-c)//2 >= i) for i in range(16)]
    assert f == [5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0]
    D = {(0, 0): 0}
    for i in range(16):
        for j in range(16):
            if (i, j) != (0, 0):
                D[i, j] = f[i]*f[j] + max(D[p] for p in [(i-1, j), (i, j-1)] if p in D)
    assert [D[i, i] for i in range(16)] == [0,36,57,80,90,100,112,115,118,121] + [124]*6
    assert prefix == 395 and D[15, 15] == 124
    print("Maximum-bar envelope: 395 + 124 = 519.")


if __name__ == "__main__":
    main()
