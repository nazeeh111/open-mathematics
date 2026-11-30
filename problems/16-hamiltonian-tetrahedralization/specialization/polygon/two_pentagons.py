"""Check the full Cartesian product of the two cap-filling sets in every fiber."""
from collections import Counter, defaultdict
from itertools import combinations, product
from verify import complex_data, fans, heights, monotone_fibers, orient, triangulations, xy


def points(t):
    bottom = [(10*x,10*y,t*h) for (x,y),h in zip(xy,heights)]
    top = [(8*x-3*y+20,3*x+7*y,10000-t*h) for (x,y),h in zip(xy,heights)]
    return bottom+top


def families(coords):
    tets,compatible,interior,incidence = complex_data(coords)
    for ids in triangulations(compatible,interior,incidence):
        yield frozenset(tets[i] for i in ids)


def flat(tet):
    return tet[-1]<5 or tet[0]>=5


def fan_indices(old_cells):
    result = []
    for offset in (0,5):
        facets = set()
        for tet in old_cells:
            tri = tuple(v-offset for v in tet if offset <= v < offset+5)
            if len(tri)==3:
                facets.add(tri)
        result.append(fans.index(facets))
    return result


def main():
    limit,strict = points(0),points(1)
    for q in combinations(range(10),4):
        v = orient(*(limit[i] for i in q))
        w = orient(*(strict[i] for i in q))
        assert w and ((not v and flat(q)) or (not flat(q) and v*w>0))
    old = set(families(limit))
    observed = defaultdict(set)
    for cells in families(strict):
        key = frozenset(t for t in cells if not flat(t))
        bottom = frozenset(t for t in cells if t[-1]<5)
        top = frozenset(tuple(i-5 for i in t) for t in cells if t[0]>=5)
        assert (bottom,top) not in observed[key]
        observed[key].add((bottom,top))
    assert set(observed) == old
    fillings,_ = monotone_fibers(3)
    sizes = Counter()
    for cells in old:
        i,j = fan_indices(cells)
        assert observed[cells] == set(product(fillings[i],fillings[j]))
        sizes[len(observed[cells])] += 1
    assert len(old) == 4365 and sum(k*v for k,v in sizes.items()) == 6347
    print('4,365 original triangulations; 6,347 lifted triangulations.')
    print('Complete coordinatewise product verified in every fiber:', sorted(sizes.items()))


if __name__ == '__main__':
    main()
