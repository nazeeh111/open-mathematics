"""Exact exterior-square test for the natural 14 planes of tr(ABC)."""
from itertools import combinations, product

from aggregation_audit import rank


def coord(i, j):
    return tuple(int(k == 4*i+j) for k in range(16))


def wedge2(a, b):
    return [a[i]*b[j]-a[j]*b[i] for i, j in combinations(range(16), 2)]


def planes():
    for i, j in combinations(range(4), 2):
        difference = tuple(a-b for a, b in zip(coord(i,i), coord(j,j)))
        yield difference, coord(i,j), coord(j,i)
    for i, j, k in combinations(range(4), 3):
        yield coord(i,j), coord(j,k), coord(k,i)
        yield coord(i,k), coord(k,j), coord(j,i)


def main():
    triples = list(planes())
    bivectors = [wedge2(a,b) for triple in triples for a,b in combinations(triple,2)]
    assert rank(bivectors) == 42
    # Each term contributes its determinant to three times normalized alternation
    # up to the same scalar. Compare in the exterior algebra, using coefficient
    # one for the image of each elementary ordered tensor.
    coordinates = list(combinations(range(16), 3))
    exterior = {key: 0 for key in coordinates}
    for i,j,k in product(range(4), repeat=3):
        ordered = (4*i+j,4*j+k,4*k+i)
        if len(set(ordered)) == 3:
            inversions = sum(x > y for x,y in combinations(ordered,2))
            exterior[tuple(sorted(ordered))] += (-1)**inversions
    for u,v,w in triples:
        for a,b,c in coordinates:
            determinant = (u[a]*(v[b]*w[c]-v[c]*w[b]) +
                           u[b]*(v[c]*w[a]-v[a]*w[c]) +
                           u[c]*(v[a]*w[b]-v[b]*w[a]))
            exterior[a,b,c] -= 3*determinant
    assert not any(exterior.values())
    print('14 planes, 42 independent bivectors, 560 exterior coordinates matched.')


if __name__ == '__main__':
    main()
