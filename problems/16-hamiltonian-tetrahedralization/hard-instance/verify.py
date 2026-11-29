"""Audit the finite obstruction to every pulling apex and strict integer realization."""
from collections import Counter
from itertools import combinations
import argparse
import json
from generate import HERE, incidence, make_sphere, mckay_sphere, supports


def verify_nonham(rotation):
    n = len(rotation)
    neighbors = [sum(1 << (v-1) for v in row) for row in rotation]
    calls = 0

    def closes(v, unseen):
        nonlocal calls
        calls += 1
        if not unseen:
            return bool(neighbors[v] & 1)
        # An unused vertex must have two neighbors among the unused vertices
        # and the two ends of the path if it is ever to lie on a completion.
        available = unseen | (1 << v) | 1
        test = unseen
        while test:
            bit = test & -test
            if (neighbors[bit.bit_length()-1] & available).bit_count() < 2:
                return False
            test ^= bit
        choices = neighbors[v] & unseen
        while choices:
            bit = choices & -choices
            if closes(bit.bit_length()-1, unseen ^ bit):
                return True
            choices ^= bit
        return False

    assert not closes(0, (1 << n)-2)
    return calls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-coplanarity', action='store_true',
                        help='also check the exact orientation of all vertex quadruples')
    options = parser.parse_args()
    facets, blocks = make_sphere()
    data = json.loads((HERE/'polytope.json').read_text())
    assert len(data['vertices']) == 84
    assert [tuple(t) for t in data['facets']] == facets
    assert supports(data['vertices'], facets)
    assert len(set(map(frozenset,facets))) == 164
    edges = incidence(facets)
    assert len(edges) == 246
    _, rotation = mckay_sphere()
    calls = verify_nonham(rotation)
    affected = Counter()
    for block in blocks:
        local = {facets.index(f): i+1 for i,f in enumerate(block)}
        assert len(local) == 37
        cut_neighbors = []
        for idx, i in local.items():
            inner = []
            for edge in combinations(facets[idx],2):
                pair = edges[tuple(sorted(edge))]
                other = next(t for t in pair if t != idx)
                if other in local:
                    inner.append(local[other])
                else:
                    cut_neighbors.append(i)
            # i = 1,...,37 in zero-based dual graph; deleted dual vertex = 0.
            assert set(inner) == {j-1 for j in rotation[i] if j != 1}
        assert sorted(cut_neighbors) == sorted(j-1 for j in rotation[0])
        for v in set(t for f in block for t in f):
            affected[v] += 1
    assert set(affected) == set(range(84))
    assert max(affected.values()) == 1
    if options.check_coplanarity:
        points = data['vertices']
        count = 0
        for i,j,k in combinations(range(len(points)),3):
            a = points[i]
            u = [p-q for p,q in zip(points[j],a)]
            v = [p-q for p,q in zip(points[k],a)]
            h = [u[(t+1)%3]*v[(t+2)%3]-u[(t+2)%3]*v[(t+1)%3]
                 for t in range(3)]
            value = sum(m*n for m,n in zip(h,a))
            for x,y,z in points[k+1:]:
                assert h[0]*x+h[1]*y+h[2]*z != value
                count += 1
        print(f'{count} vertex quadruples have nonzero determinant.')
    print(f'84 apices audited; each preserves three complete 37-node fragments.')
    print(f'Base graph has no Hamiltonian cycle ({calls} DFS prefixes).')
    print('84 extreme vertices, 246 edges, 164 strict triangular facets.')


if __name__ == '__main__':
    main()
