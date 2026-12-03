"""Enumerate extremal linear triple packings and certify their scalar obstruction."""
from itertools import combinations, permutations, product

sites = tuple(range(8))
lines = ((2, 3, 4), (5, 6, 7), (0, 3, 6), (1, 4, 7),
         (0, 2, 7), (1, 3, 5), (1, 2, 6), (0, 4, 5))
pairs = frozenset(combinations(sites, 2))
used = frozenset(pair for line in lines for pair in combinations(line, 2))
matching = sorted(pairs - used)
assert len(matching) == 4 and len(set(sum((list(p) for p in matching), []))) == 8


def covers(remaining):
    if not remaining:
        yield frozenset()
        return
    i, j = min(remaining)
    for k in sites:
        triple = tuple(sorted((i, j, k)))
        edges = frozenset(combinations(triple, 2))
        if len(set(triple)) == 3 and edges <= remaining:
            for rest in covers(remaining - edges):
                yield rest | {triple}


def relabelings():
    for targets in permutations(matching):
        for flips in product(range(2), repeat=4):
            mapping = {}
            for source, target, flip in zip(matching, targets, flips):
                mapping.update(zip(source, target[::-1] if flip else target))
            yield frozenset(tuple(sorted(mapping[i] for i in line)) for line in lines)


packings = set(covers(used))
assert packings == set(relabelings())
columns = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1),
           (1, 1, 2), (1, 2, 1), (0, 1, 1), (1, 0, 2))
moments = [tuple(col[i]*col[j] % 3 for col in columns)
           for i, j in combinations((0, 1, 2), 2)]
moments += [tuple(col[i]**2 % 3 for col in columns) for i in range(3)]
kernel = {w for w in product(range(3), repeat=8)
          if all(sum(x*y for x, y in zip(row, w)) % 3 == 0 for row in moments)}
assert kernel == {tuple(x % 3 for x in (e-d, d-e, -d-e, d, e, d+e, -e, -d))
                  for d, e in product(range(3), repeat=2)}
assert not any(all(w) for w in kernel)
print(f"{len(packings)} packings for the fixed matching, one relabeling orbit")
print(f"{len(kernel)} moment-kernel vectors, none of full support")
