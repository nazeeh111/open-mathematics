"""Test whether signed local convex dissections can replace the global embedding."""
from collections import Counter
from functools import cache
from itertools import combinations, pairwise, permutations
from count import count_by_residual_conflicts, orientation
from near_hull import boundary_and_interior

POINTS = ((3,183),(114,68),(87,90),(77,130),(147,61),(118,9),(65,198),(27,163))
WITNESS = (0,5,2,4,7,3,1,6)


@cache
def empty_convex(face):
    edges = tuple(pairwise(face+face[:1]))
    for a,b in edges:
        if any(orientation(POINTS[a],POINTS[b],POINTS[c]) <= 0
               for c in face if c not in (a,b)):
            return False
    return not any(all(orientation(POINTS[a],POINTS[b],p)>0 for a,b in edges)
                   for p in POINTS)


@cache
def histogram(word):
    if len(word) == 2:
        return Counter({0:1})
    answer = Counter()
    for size in range(1,len(word)-1):
        for middle in combinations(range(1,len(word)-1),size):
            slots = (0,) + middle + (len(word)-1,)
            if not empty_convex(tuple(word[i] for i in slots)):
                continue
            counts = Counter({1:1})
            for i,j in pairwise(slots):
                joined = Counter()
                for n,x in counts.items():
                    for m,y in histogram(word[i:j+1]).items():
                        joined[n+m] += x*y
                counts = joined
            answer.update(counts)
    return answer


def signed(word):
    return sum((-1)**(len(word)-2-faces)*multiplicity
               for faces,multiplicity in histogram(word).items())


if __name__ == '__main__':
    assert histogram(WITNESS) == {4:2,5:7,6:6}
    assert signed(WITNESS) == 1
    boundary = tuple(POINTS.index(p) for p in boundary_and_interior(POINTS)[0])
    total = 0
    for tail in permutations(i for i in range(len(POINTS)) if i != boundary[0]):
        word = boundary[:1]+tail
        if tuple(i for i in word if i in boundary) == boundary:
            total += signed(word)
    actual = count_by_residual_conflicts(POINTS)
    print(f"Signed local sum {total}; polygonalizations {actual}.")
    assert total != actual
