"""Exact clique partition of the alphabet avoiding the neutral seed set."""
from verify import P, SEED, check, mask, ball
from itertools import combinations


def partition():
    # The seed X is maximal. Its non-neutral points remain available.
    candidates = {x for x in range(P) if mask(x) == 2}
    check(all(mask(x) for x in range(P)), "the seed does not dominate")
    transversal = set(SEED[2] + SEED[3])
    check(len(candidates) == 104 and transversal <= candidates, "residual domain")
    contact = {x: {y for y in candidates if ball(x) >> y & 1} for x in candidates}
    remaining, groups = candidates.copy(), []
    while remaining:
        for x in sorted(remaining, key=lambda y: (len(contact[y] & remaining), y)):
            block = contact[x] & remaining
            if all(block <= contact[y] for y in block):
                groups.append(tuple(sorted(block)))
                remaining.difference_update(block)
                break
        else:
            raise ValueError("no simplicial vertex")
    # Recheck the certificate by a direct digit comparison.
    def confusable(a, b):
        for _ in range(5):
            if (a-b) % 7 in (2, 3, 4, 5):
                return False
            a, b = a//7, b//7
        return True
    check({x for c in groups for x in c} == candidates, "partition coverage")
    check(sum(map(len, groups)) == len(candidates), "partition overlap")
    check(len(groups) == len(transversal) == 45, "partition number")
    check(all(confusable(x,y) for c in groups for x,y in combinations(c,2)),
          "nonclique in partition")
    check(all(not confusable(x,y) for x,y in combinations(transversal,2)),
          "nonindependent transversal")
    return groups


if __name__ == "__main__":
    blocks = partition()
    for b in blocks:
        print(*b)
    print("PASS", len(blocks), "cliques on", sum(map(len, blocks)), "words")
