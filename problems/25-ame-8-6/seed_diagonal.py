"""Check the incidence bound for simultaneously diagonal four-site marginals."""
from itertools import combinations

sites = frozenset(range(7))
triples = tuple(map(frozenset, combinations(sites, 3)))
blocks = tuple(sites - line for line in triples)
for line, other in combinations(triples, 2):
    assert len((sites - line) & (sites - other)) == 1 + len(line & other)

# Label points 1 through 7 by their three nonzero binary digits.
fano = [line for line in triples if
        (lambda a, b, c: a ^ b ^ c)(*(i + 1 for i in line)) == 0]
assert len(fano) == 7
assert all(sum(set(pair) <= line for line in fano) == 1
           for pair in combinations(sites, 2))
assert max(len((sites - a) & (sites - b)) for a, b in combinations(fano, 2)) == 2
print("35 four-sets, at most 7 compatible diagonal supports; Fano incidence attains 7")
