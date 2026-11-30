"""Compare full-hull enumeration with face-chain and flip counts on a pentagon."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'obstruction'))
from enumerate import complex_data, orient, triangulations

xy = [(0,0), (5,0), (7,3), (4,7), (0,5)]
heights = [1,-1,5,2,4]
at_zero = [(x,y,0) for x,y in xy] + [(3,3,100)]
at_one = [(x,y,h) for (x,y),h in zip(xy,heights)] + [at_zero[5]]
fans = [frozenset(tuple(sorted((i,(i+j)%5,(i+j+1)%5))) for j in range(1,4))
        for i in range(5)]
base_tets = list(combinations(range(5),4))


def full_hull(points):
    fibers = [set() for _ in fans]
    tets, compatible, interior, incidence = complex_data(points)
    for labeling in triangulations(compatible,interior,incidence):
        cells = [tets[j] for j in labeling]
        surfaces = frozenset(t[:3] for t in cells if t[-1]==5)
        rim_only = frozenset(t for t in cells if t[-1]!=5)
        i = fans.index(surfaces)
        assert rim_only not in fibers[i]
        fibers[i].add(rim_only)
    return fibers


def normalized_integral(fan):
    total = 0
    for tri in fan:
        a,b,c = (xy[i] for i in tri)
        area2 = (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
        assert area2 > 0
        total += area2*sum(heights[i] for i in tri)
    return total


def monotone_fibers(start):
    energies = list(map(normalized_integral,fans))
    fillings = [set() for _ in fans]

    def ascend(i, filling):
        fillings[i].add(filling)
        for j in range(5):
            changed = fans[i]-fans[j]
            if energies[j] <= energies[i] or len(changed)!=2:
                continue
            quad = tuple(sorted(set.union(*(set(tri) for tri in changed))))
            assert len(quad)==4 and quad not in filling
            ascend(j, filling|{quad})
    ascend(start, frozenset())
    return fillings,energies


def chain_fibers(lower):
    targets = []
    for fan in fans:
        target = Counter(fan)
        target.subtract(lower)
        targets.append(target)
    fillings = [set() for _ in fans]
    for k in range(6):
        for subset in combinations(base_tets,k):
            boundary = Counter()
            for tet in subset:
                volume = orient(*(at_one[i] for i in tet))
                assert volume
                sign = 1 if volume>0 else -1
                for s in range(4):
                    boundary[tet[:s]+tet[s+1:]] += sign*(-1)**s
            for i,target in enumerate(targets):
                if boundary==target:
                    fillings[i].add(frozenset(subset))
    return fillings


def main():
    for indices in combinations(range(6),4):
        v,w = [orient(*(p[i] for i in indices)) for p in (at_zero,at_one)]
        assert w and ((not v and 5 not in indices) or (v*w>0 and 5 in indices))
    lower = frozenset(t for t in combinations(range(5),3)
                      if all(orient(*(at_one[i] for i in t),at_one[j]) > 0
                             for j in range(5) if j not in t))
    start = fans.index(lower)
    assert start == 3
    assert full_hull(at_zero) == [{frozenset()} for _ in fans]
    full = full_hull(at_one)
    from_flips,energies = monotone_fibers(start)
    assert full == chain_fibers(lower) == from_flips
    assert list(map(len,full)) == [1,1,2,1,1]
    print('fan    6*integral    cap sizes in all fillings')
    for i,group in enumerate(full):
        print(f'{i:3}    {energies[i]:10}    {sorted(map(len,group))}')
    print('All six lifted triangulations verified independently by cap and full-hull enumeration.')


if __name__=='__main__':
    main()
