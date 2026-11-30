"""Check the exact data for the regular lifting and chart obstructions."""
from collections import Counter
from itertools import combinations, pairwise, product
from count import orientation, is_simple

SMALL = ((0,0),(6,0),(0,6),(1,1),(4,1),(1,4))
BLOCKS = (
    ((0,0),(222,180),(432,-6),(109,29),(220,119),(325,26)),
    ((10000,5000),(10120,5114),(10420,5054),(10090,5028),(10150,5085),(10300,5055)),
    ((20000,0),(20204,150),(20486,-54),(20115,16),(20217,91),(20358,-11)),
)
CAPS = ((22001,-5000),(-2003,-4801))
MARKED = {(0,4),(1,5),(2,3)}


def check_block(points):
    for i in range(3):
        j = (i+1)%3
        for coord in (0,1):
            assert (points[i][coord]+2*points[3+j][coord]
                    == points[j][coord]+2*points[3+i][coord])


def verify_cycle(points, order):
    assert sorted(order) == list(range(len(points)))
    assert all(orientation(*t) for t in combinations(points,3))
    assert is_simple(points, order + order[:1])
    return {tuple(sorted(edge)) for edge in pairwise(order + order[:1])}


if __name__ == "__main__":
    check_block(SMALL)
    assert MARKED <= verify_cycle(SMALL, (0,4,1,5,2,3))
    histogram = Counter()
    for tail in product((1,-1), repeat=5):
        signs = (1,) + tail
        support = 0
        for i,j in combinations(range(6),2):
            values = [signs[k]*orientation(SMALL[i],SMALL[j],SMALL[k])
                      for k in range(6) if k not in (i,j)]
            support += min(values)>0 or max(values)<0
        histogram[support] += 1
    assert histogram == {0:16,3:7,4:6,5:3}

    points = sum(BLOCKS, ()) + CAPS
    path = (0,4,1,5,3,2)
    order = tuple(i+6*b for b in range(3) for i in path) + (18,19)
    edges = verify_cycle(points, order)
    for b,block in enumerate(BLOCKS):
        check_block(block)
        assert all((i+6*b,j+6*b) in edges for i,j in MARKED)
    assert max(x for x,y in BLOCKS[0]) < min(x for x,y in BLOCKS[1])
    assert max(x for x,y in BLOCKS[1]) < min(x for x,y in BLOCKS[2])
    assert max(y for x,y in BLOCKS[0]+BLOCKS[2]) < min(y for x,y in BLOCKS[1])
    print("Both spanning polygons and the three-block separation certificate verified.")
    print("Six-point supporting-pair histogram over sign vectors:", sorted(histogram.items()))
