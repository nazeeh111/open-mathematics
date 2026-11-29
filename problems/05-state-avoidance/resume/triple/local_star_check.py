"""Independently check the local-star family and the aligned-schedule obstruction."""
from itertools import combinations
from gates import cost, sync


def run():
    for m in range(3, 9):
        b = list(range(1,m)) + [0,m]
        # gates.cost designates target zero, so rotate labels to put q first.
        tested = 0
        for size in range(m):
            for extra in combinations(range(1,m), size):
                E = {0,*extra}
                group = all((x-y)%m in E for x in E for y in E)
                for k in range(m):
                    a = [m if x in E else (x+k)%m for x in range(m)] + [k]
                    assert sync(a,b) == (not group)
                    if not group:
                        distance = cost(relabel_at(m,a),relabel_at(m,b),False)
                        assert distance is not None and distance <= 2*m
                    tested += 1
        print('circle', m, 'instances', tested)
    # Permute alternate cosets in opposite cyclic orders; this outer
    # permutation cannot be expressed as one power of b.
    for m, g, E in [(12,3,{0,1,3}), (24,6,{0,2,4,6})]:
        pi = [(i + (g if (i % g) % 2 == 0 else -g))%m for i in range(m)]
        assert len({(y-x)%m for x,y in enumerate(pi)}) == 2
        a = [m if i in E else pi[i] for i in range(m)] + [pi[0]]
        b = list(range(1,m)) + [0,m]
        assert sync(a,b)
        distance = cost(relabel_at(m,a),relabel_at(m,b),False)
        assert distance <= 2*m
        print('mixed coset orders', m, g, 'exact distance', distance)
    m, k = 20, 4
    E = {0,1,19}
    a = [m if x in E else (x+k)%m for x in range(m)] + [k]
    b = list(range(1,m)) + [0,m]
    assert sync(a,b)
    aligned = [4+sum((v-k)%m for v in (e,e,-2*e)) for e in (1,-1)]
    assert aligned == [52,52]
    assert cost(relabel_at(m,a),relabel_at(m,b),False) == 13
    states = set(range(m+1))
    word = 'abaaaaabbaaaa'
    for c in word:
        states = {(a if c=='a' else b)[i] for i in states}
    assert len(word)==13 and m not in states
    print('circle 20: aligned', aligned, 'shortest', word)


def relabel_at(m,c):
    return [(c[i]+1)%(m+1) for i in (m,*range(m))]


if __name__ == '__main__':
    run()
