"""Test the cost-four exclusion for an opposite pair history with coefficient six."""

from itertools import combinations, permutations
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent


def check():
    cycles = [
        c for k in range(2, 5) for c in permutations(range(4), k) if c[0] == min(c)
    ]
    earliest = {}

    def visit(matching, seen, moves, pre):
        count = sum(
            all(not (mask >> j & 1) or not (dep & ~mask) for j, dep in enumerate(pre))
            for mask in range(1 << len(moves))
        )
        cuts = []
        for i, j in combinations(range(len(moves)), 2):
            if not (pre[j] >> i & 1) and len(moves[i]) == len(moves[j]) == 2:
                required = pre[i] | pre[j] | 1 << i | 1 << j
                cuts.append(
                    sum(len(c) for k, c in enumerate(moves) if required >> k & 1)
                )
        earliest.setdefault(count - 1, set()).add(min(cuts) if cuts else None)
        for cycle in cycles:
            following = matching[:]
            adds = set()
            for k, i in enumerate(cycle):
                following[i] = matching[cycle[k - 1]]
                adds.add((i, following[i]))
            if not seen.isdisjoint(adds):
                continue
            deps = 0
            for j, old in enumerate(moves):
                if not set(old).isdisjoint(cycle):
                    deps |= (1 << j) | pre[j]
            visit(following, seen | adds, moves + [cycle], pre + [deps])

    visit(list(range(4)), {(i, j) for i in range(4) for j in (i, i ^ 1)}, [], [])
    assert earliest[6] == {4}
    return earliest


def driver():
    check()
    return runpy.run_path(str(HERE / "balanced-four.py"))


if __name__ == "__main__":
    refined = runpy.run_path(str(HERE / "refined-four.py"))
    refined["condition"].__globals__["frontier_path"] = HERE / "six-cost-grid.txt"
    driver()["run"](refined["condition"], short_pair_cut=True)
