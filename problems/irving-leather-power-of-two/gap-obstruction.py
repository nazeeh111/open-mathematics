"""Verify that four disjoint stable rounds can outperform every order-five Latin profile."""
from itertools import permutations
from math import factorial

N = 5
PEOPLE = tuple(range(N))
ORDERS = list(permutations(PEOPLE))
SEED = [(0,1,3,4,2), (1,0,4,2,3), (2,3,0,1,4), (3,4,2,0,1), (4,2,1,3,0)]
GAPS = [0,3,3,1,2]


def family(men, women):
    return [p for p in ORDERS if all(women[w].index(i) > women[w].index(p.index(w))
            for i in PEOPLE for w in men[i][:men[i].index(p[i])])]


def profile(rounds, gaps):
    missing = rounds[-1]
    men = []
    women = []
    for i in PEOPLE:
        order = [p[i] for p in rounds[:-1]]
        order.insert(gaps[i], missing[i])
        men.append(order)
    for w in PEOPLE:
        order = [p.index(w) for p in rounds[:-1]]
        owner = missing.index(w)
        order.insert(gaps[owner], owner)
        women.append(order[::-1])
    return men, women


def reduced(prefix):
    if len(prefix) == N:
        yield prefix
        return
    t = len(prefix)
    for p in ORDERS:
        if p[0] == t and p[t] == 0 and all(
                all(a != b for a, b in zip(q, p)) for q in prefix):
            yield from reduced(prefix + [p])


if __name__ == '__main__':
    counts = [len(family(*profile(r, [N-1]*N))) for r in reduced([])]
    men, women = profile(SEED, GAPS)
    stable = family(men,women)
    assert all(sorted(row) == list(PEOPLE) for row in men+women)
    assert all(p in stable for p in SEED[:-1])
    print('reduced Latin squares',len(counts),'Latin maximum',max(counts))
    print('men',men,'women',women)
    print('stable matchings',len(stable),'out of',factorial(N))
    print(*stable, sep='\n')
