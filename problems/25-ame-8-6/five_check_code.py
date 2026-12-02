"""Enumerate the logical qubit Paulis for the order-32 test code."""
from collections import Counter
from itertools import combinations, product


def pauli(a, u, v):
    twisted = (2*a % 8) ^ (3 if a & 4 else 0)
    x = sum((u ^ ((a & i).bit_count() % 2)) << i for i in range(8))
    z = sum((v ^ ((twisted & i).bit_count() % 2)) << i for i in range(8))
    return x,z


def bracket(left,right):
    return ((left[0]&right[1]).bit_count() + (left[1]&right[0]).bit_count()) % 2


def verify():
    code = {pauli(a,u,v) for a,u,v in product(range(8),range(2),range(2))}
    leaders = {}
    normal = {}
    for x,z in product(range(256),repeat=2):
        if any(bracket((x,z),w) for w in code):
            continue
        coset = min((x^u,z^v) for u,v in code)
        normal[x,z] = coset
        leaders[coset] = min(leaders.get(coset,8),(x|z).bit_count())
    profile=Counter(leaders.values())
    assert profile == {0:1, 3:28, 4:35}
    abelian=[]
    for subset in combinations(range(8),4):
        mask=sum(1<<i for i in subset)
        labels={logical for (x,z),logical in normal.items() if not (x|z)&~mask}
        assert len(labels)==8
        if all(not bracket(a,b) for a,b in product(labels,repeat=2)):
            abelian.append(frozenset(labels))
    multiplicities=Counter(Counter(abelian).values())
    assert multiplicities == {2:7}
    print('Logical coset minimum weights:',profile)
    print('Abelian eight-label sets on four sites, by multiplicity:',multiplicities)


if __name__ == '__main__':
    verify()
