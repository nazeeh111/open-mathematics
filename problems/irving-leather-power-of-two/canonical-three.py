"""Enumerate coefficient-three four-person histories and transported edge masks."""

from collections import defaultdict
from itertools import combinations, permutations

cycles = [p for k in range(2, 5) for p in permutations(range(4), k) if p[0] == min(p)]
cross = {(i, j) for i in range(4) for j in range(4) if i // 2 != j // 2}
masks = defaultdict(set)


def visit(matching, used, supports, ancestors):
    n = len(supports)
    count = sum(
        all(not (s >> j & 1) or not needed & ~s for j, needed in enumerate(ancestors))
        for s in range(1 << n)
    )
    if count == 4:
        local_cut = any(not ancestors[j] >> i & 1 for i, j in combinations(range(n), 2))
        masks[local_cut].add(frozenset((i, j ^ 1) for i, j in used))
    if count >= 4:
        return
    for p in cycles:
        edges = {(i, matching[p[k - 1]]) for k, i in enumerate(p)}
        if not edges <= cross or edges & used:
            continue
        m = list(matching)
        for i, j in edges:
            m[i] = j
        dep = 0
        for j, old in enumerate(supports):
            if old.intersection(p):
                dep |= (1 << j) | ancestors[j]
        visit(m, used | edges, supports + [set(p)], ancestors + [dep])


if __name__ == "__main__":
    visit((0, 1, 2, 3), set(), [], [])
    for cut, group in sorted(masks.items()):
        minimal = {p for p in group if not any(q < p for q in group)}
        print(
            "local cut",
            cut,
            "edge counts",
            sorted({len(p) for p in group}),
            "minimal masks",
            len(minimal),
        )
        if not cut:
            print("free cross edges", sorted(tuple(sorted(cross - p)) for p in minimal))
        else:
            print("used cross masks", sorted(tuple(sorted(p)) for p in minimal))
