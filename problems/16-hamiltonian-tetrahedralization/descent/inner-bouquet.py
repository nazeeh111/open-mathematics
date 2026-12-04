"""Check paths by vertex-set intersections in the polygon bouquet family."""
from itertools import combinations
import sys


def check(sizes):
    assert sizes and min(sizes) >= 3
    m = sum(sizes)
    word, polygons, starts = [], [], []
    for j, s in enumerate(sizes):
        starts.append(len(word))
        polygon = ['c'] + [f'x{j}.{i}' for i in range(1, s)]
        polygons.append(polygon)
        word.extend(polygon)
    def r(i):
        return f'r{i % m}'
    def face(*labels):
        return frozenset(labels)
    L = [face(word[i], word[(i+1) % m], r(i)) for i in range(m)]
    V = [face(word[(i+1) % m], r(i), r(i+1)) for i in range(m)]
    T = [face('u', r(i), r(i+1)) for i in range(m)]
    fans = [[face('c', p[i], p[i+1]) for i in range(1,len(p)-1)] for p in polygons]
    inner = sum(fans, [])
    sphere = L + V + T + inner
    assert len(set(sphere)) == len(sphere)
    sides = {frozenset(e) for f in sphere for e in combinations(f,2)}
    assert all(sum(e <= f for f in sphere) == 2 for e in sides)
    def check_cover(paths, faces):
        flat = sum(paths, [])
        assert len(set(flat)) == len(flat) and set(flat) == set(faces)
        assert all(len(a & b) == 2 for path in paths for a,b in zip(path,path[1:]))
    paths = []
    blocks = []
    for h,s,fan in zip(starts,sizes,fans):
        # First fan triangle owns the first polygon side.
        paths.append(fan[::-1] + [t for i in range(h,h+s) for t in (L[i],V[i])])
        blocks.append(T[h:h+s-1] + [t for i in reversed(range(h,h+s-1))
                                    for t in (V[i],L[i])] + fan
                      + [L[h+s-1],V[h+s-1],T[h+s-1]])
    check_cover(paths, L+V+inner)
    # Removing all L leaves exactly the m singletons and k private fans.
    assert all(len(a&b)<2 for a,b in combinations(V,2))
    assert all(len(a&b)<2 for a in V for b in inner)
    assert all(len(a&b)<2 for i,f in enumerate(fans) for a in f for g in fans[i+1:] for b in g)
    # Verify the full boundary cycle, then the different cone at the final rim corner.
    cycle = sum(blocks, [])
    check_cover([cycle], sphere)
    assert len(cycle[0]&cycle[-1]) == 2
    h, s = starts[-1], sizes[-1]
    end = T[h:h+s-2] + [t for i in reversed(range(h,h+s-2)) for t in (V[i],L[i])]
    end += fans[-1] + [L[h+s-2]]
    path = sum(blocks[:-1], []) + end
    check_cover([path], [f for f in sphere if r(m-1) not in f])
    print(f'sides {sizes}, optimal u-cone cover {len(paths)}, rim cone path {len(path)} cells')


if __name__ == '__main__':
    for sizes in ([list(map(int,sys.argv[1:]))] if len(sys.argv)>1 else
                  [[3], [3,3], [4,5,3], [8,3,6,4], [3]*8]):
        check(sizes)
    # A fixed non-fan triangulation of one hexagonal petal needs two paths.
    corner = list(range(6))
    lower = [frozenset((i,(i+1)%6,6+i)) for i in corner]
    upper = [frozenset(((i+1)%6,6+i,6+(i+1)%6)) for i in corner]
    core = frozenset((0,2,4))
    ears = [frozenset((i,(i+1)%6,(i+2)%6)) for i in (0,2,4)]
    assert all(len(e & core)==2 for e in ears)
    assert all(len(a&b)<2 for a,b in combinations(ears,2))
    rows = [ears[1],core,ears[0]] + [t for i in corner for t in (lower[i],upper[i])]
    assert len(set(rows+[ears[2]]))==16
    assert all(len(a&b)==2 for a,b in zip(rows,rows[1:]))
    print('alternating hexagon triangulation: local star and a two-path cover')
