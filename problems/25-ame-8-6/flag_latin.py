"""Compatibility of Latin permutation rows on the Pandya five-site marginal."""
from itertools import permutations
from flag_extension import table, transition


def relative(p, q):
    inv = {y: x for x,y in enumerate(p)}
    return tuple(inv[y] for y in q)


def clique(vertices, adjacent):
    if not vertices:
        return 0
    best = 0
    for i, p in enumerate(vertices):
        after = [q for q in vertices[i+1:] if q in adjacent[p]]
        best = max(best, 1 + clique(after, adjacent))
    return best


def main():
    seed = table()
    derangements = [p for p in permutations(range(6)) if all(i != a for i,a in enumerate(p))]
    for translated, logical in permutations(range(4), 2):
        weak = {p for p in derangements if transition(seed,translated,logical,p) <= 33}
        adjacent = {p: {q for q in weak if relative(p,q) in weak} for p in weak}
        bound = 1 + clique(sorted(weak), adjacent)
        print(translated, logical, len(weak), bound, flush=True)
        assert len(weak) == 13 and bound == 2


if __name__ == '__main__':
    main()
