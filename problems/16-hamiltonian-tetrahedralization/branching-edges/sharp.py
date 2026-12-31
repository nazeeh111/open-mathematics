"""Test the two sharp bounds on runs as the number of lost cells varies."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import lcm
from mesh import Boundary, changes, key, path, shell


def witness(b, s, lost_all=False):
    assert b >= 0 and s >= 1
    if lost_all:
        assert b > 0 and s == 1
    j = 0 if lost_all else s-int(b > 0)
    t = b if lost_all else b+max(1, 2*j)
    # Shift by an interior point to put the origin inside.
    pts = [(-Q(1, 4), 0, 1), (-Q(1, 4), 0, -1)]
    for a in range(t+1):
        z = Q(2*a-t, 3*t)
        pts.append((Q(3, 4)-z*z, z, 0))
    old = [(0, 1, x+2, x+3) for x in range(t)]
    original = shell(old)
    choices = []
    if b:
        choices.extend((f, None) for f in sorted(original & shell(old[:b])))
    for i in range(b, b+2*j, 2):
        choices.append(((0, i+3), i))
    for face, _ in choices:
        center = [sum((Q(pts[h][d]) for h in face), Q())/len(face)
                  for d in range(3)]
        pts.append(tuple((1+Q(1, 2**20))*x for x in center))
    scale = lcm(*(x.denominator for p in pts for x in p))
    P = [tuple(int(x*scale) for x in p) for p in pts]
    n = t+3
    B = Boundary(P, range(n), original, False)
    H = list(old)
    for x, (f, i) in enumerate(choices, n):
        visible = B.add(x)
        if i is None:
            assert visible == {f}
            k, = [a for a, c in enumerate(H) if set(f) <= set(c)]
            y, = set(H[k])-set(f)
            branch = [key((*e, x, y)) for e in combinations(f, 2)]
            placed = {H[k], key((*f, x))}
            assert changes(P, placed, set(branch)) == {(2, 3): 1}
            for u, v, w in permutations(branch):
                if k and len(set(u) & set(H[k-1])) != 3:
                    continue
                if k+1 < len(H) and len(set(w) & set(H[k+1])) != 3:
                    continue
                H[k:k+1] = [u, v, w]
                break
            else:
                raise AssertionError('no route')
        else:
            a, d = (key((*f, i+j)) for j in (2, 4))
            assert visible == {a, d}
            k = H.index(old[i])+1
            assert H[k] == old[i+1]
            H[k:k] = [key((*a, x)), key((*d, x))]
        path(H)
        assert shell(H) == set(B.support)

    # This hull is simplicial. No new pair is an edge of it.
    assert all(sum(x >= n for x in f) <= 1 for f in B.support)
    assert len(P)-n == 2*b+s+int(lost_all)
    assert len(set(old)-set(H)) == b
    assert sum(c not in old and (i == 0 or H[i-1] in old)
               for i, c in enumerate(H)) == s
    return len(H)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    sizes = [witness(b, s) for b in range(5) for s in range(1, 5)]
    sizes.extend(witness(b, 1, True) for b in range(1, 5))
    print(len(sizes), 'equality checks passed, with', sum(sizes), 'cells in total.')
