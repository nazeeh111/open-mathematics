"""Four-person history checks used for the two-cut comparison."""

from itertools import combinations, permutations


def main():
    profiles = {}
    terminal = {}
    cycles = [
        cycle
        for size in range(2, 5)
        for cycle in permutations(range(4), size)
        if cycle[0] == min(cycle)
    ]

    def visit(current, seen, moves, past, cost):
        ideals = sum(
            all(not mask >> i & 1 or dep & ~mask == 0 for i, dep in enumerate(past))
            for mask in range(1 << len(moves))
        )
        cuts = sum(
            not (past[j] >> i & 1) for i, j in combinations(range(len(moves)), 2)
        )
        profiles.setdefault(cuts, set()).add(ideals - 1)
        for final in ((1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)):
            if all((i, current[j]) not in seen for i, j in enumerate(final)):
                terminal[cost + 4] = terminal.get(cost + 4, 0) + 1
        for cycle in cycles:
            nxt = current[:]
            for j, i in enumerate(cycle):
                nxt[i] = current[cycle[j - 1]]
            add = {(i, nxt[i]) for i in cycle}
            if not seen.isdisjoint(add):
                continue
            pred = 0
            for i, old in enumerate(moves):
                if not set(cycle).isdisjoint(old):
                    pred |= (1 << i) | past[i]
            visit(nxt, seen | add, moves + [cycle], past + [pred], cost + len(cycle))

    visit(list(range(4)), {(i, j) for i in range(4) for j in (i, i ^ 1)}, [], [], 0)
    assert profiles == {0: {0, 1, 2, 3}, 1: {3, 4}, 2: {6}}
    assert terminal == {4: 2, 8: 6}
    print(
        "Cuts and possible two-unit coefficients:",
        sorted((k, sorted(v)) for k, v in profiles.items()),
    )
    print("Shifts and multiplicities for two changed marks:", sorted(terminal.items()))


if __name__ == "__main__":
    main()
