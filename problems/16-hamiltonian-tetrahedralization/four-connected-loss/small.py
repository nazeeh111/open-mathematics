"""Independent small-integer checks for the two-face arms and the eight-cell patch."""
from itertools import combinations, product
from geometry import det4, key
from construction import shell


def points(length):
    # The first four sites form a tetrahedron, and adding Z gives a square pyramid.
    P = [(0,0,2,1), (1,0,-1,1), (0,1,-1,1), (0,-1,-1,1)]
    x,y,u,v = range(4)
    old = [(x,y,u,v)]
    cuts = []
    for z in range(length):
        n = 16**(3**z)
        w = len(P)
        den = P[x][3]*P[y][3]*P[u][3]*P[v][3]
        row = tuple(sum(q*P[i][j]*(den//P[i][3])
                        for q,i in [(n**3,x),(n**2,y),(-n,u),(-1,v)])
                    for j in range(4))
        from math import gcd
        scale = gcd(*row)
        P.append(tuple(t//scale for t in row))
        assert P[-1][3] > 0
        cuts.append((x,y,u,v,w))
        old.extend([key(w,x,y,u),key(w,x,y,v)])
        x,y,u,v = w,u,y,x
    return P, old, cuts


def sign(P,i,j,k,r):
    d = det4(P[i], P[j], P[k], P[r])
    return (d > 0)-(d < 0)


def compact(length, scale=16):
    """Equation (fixed), with a single common denominator on the new rows."""
    den = 100*(length+1)**2
    V = [(0,0,2,1), (1,0,-1,1), (0,1,-1,1), (0,-1,-1,1)]
    P = [tuple(c*d*den for c in a)
         for d,a in zip((scale**3,scale**2,scale,1),V)]
    old = [(0,1,2,3)]
    cuts = []
    x,y,u,v = range(4)
    for _ in range(length):
        assert all(t%den == 0 for t in P[y])
        row = tuple(2*X-Z+(Y+Y//den)-U
                    for X,Y,U,Z in zip(P[x],P[y],P[u],P[v]))
        assert row[3] > 0
        w = len(P)
        P.append(row)
        cuts.append((x,y,u,v,w))
        old.extend([key(w,x,y,u),key(w,x,y,v)])
        x,y,u,v = w,u,y,x
    return P, old, cuts


def arm(P, old, cuts):
    z = len(P)-1
    first = key(0,2,3,z)
    ordering = [first, old[0]]
    for i,(x,y,u,v,w) in enumerate(cuts):
        assert key(x,y,u,v) in old
        for t,s in [(u,v),(v,u)]:
            f = lambda a: sign(P,x,y,t,a) * sign(P,x,y,t,s)
            for q in range(len(P)):
                if q not in {x,y,t}:
                    assert f(q) == (1 if q < w or q == z else -1), (i,x,y,u,v,w,q)
        if i+1 < len(cuts):
            s = sign(P,x,w,y,u)
            assert s
            assert sign(P,x,w,v,y) == s == sign(P,x,w,u,w+1)
            for q in range(len(P)):
                assert not (sign(P,x,w,y,q) == sign(P,x,w,q,u) == s)
        if i%2 == 0:
            j = ordering.index(key(x,y,u,v))
            a,b = key(w,x,u,v),key(w,y,u,v)
            if len(set(a) & set(ordering[j-1])) != 3:
                a,b = b,a
            ordering[j:j+1] = [a,b]
        else:
            positions = [j for j,c in enumerate(ordering) if x in c and y in c]
            j,k = positions
            assert k == j+1
            a,b = key(w,x,y,u),key(w,x,y,v)
            if len(set(a) & set(ordering[j])) != 3:
                a,b = b,a
            ordering[k:k] = [a,b]
    assert all(len(set(a) & set(b)) == 3 for a,b in zip(ordering,ordering[1:]))
    assert len(set(old)-set(ordering)) == 3*len(cuts)//2
    assert shell(ordering) == shell(old+[first])
    for f in shell(ordering):
        signs = [sign(P,*f,i) for i in range(len(P)) if i not in f]
        assert all(x >= 0 for x in signs) or all(x <= 0 for x in signs)
        if set(f) <= {1,2,3,z}:
            assert signs.count(0) == 1
        else:
            assert signs.count(0) == 0
    return len(ordering)


def enumerate_region(P, old):
    """Uniform hull. Enumerate every mesh by filling one uncovered triangle."""
    labels = range(len(P))
    cells = list(combinations(labels,4))
    all_cells = (1 << len(cells))-1
    owners = {t:{j for j,c in enumerate(cells) if set(t)<set(c)}
              for t in combinations(labels,3)}
    boundary = set()
    for f in owners:
        signs = {sign(P,*f,i) for i in labels if i not in f}
        assert 0 not in signs
        if len(signs) == 1:
            boundary.add(f)
    assert boundary == shell(old)
    ban = [1 << j for j in range(len(cells))]
    for five in combinations(labels,5):
        A = {t for k,t in enumerate(five)
             if (-1)**k*sign(P,*[x for x in five if x!=t]) > 0}
        B = set(five)-A
        assert sorted([len(A),len(B)]) == [2,3]
        for u,v in [(A,B),(B,A)]:
            mask = sum(1<<j for j,c in enumerate(cells) if v<=set(c))
            for j,c in enumerate(cells):
                if u<=set(c):
                    ban[j] |= mask
    faces = [set(combinations(c,3)) for c in cells]
    seen = set()
    def fill(opened, chosen, available):
        if not opened:
            K = frozenset(chosen)
            assert K not in seen
            seen.add(K)
            return
        nt = min(opened,key=lambda f:(sum((available>>i)&1 for i in owners[f]),f))
        for i in owners[nt]:
            if (available>>i)&1:
                fill(opened ^ faces[i], chosen+[i], available & ~ban[i])
    fill(boundary, [], all_cells)
    hits = []
    for K in seen:
        source, = owners[0,2,3] & K
        target, = owners[1,2,3] & K
        follows = {j:{i for i in K if len(set(cells[i])&set(cells[j])) == 3} for j in K}
        def path(node,todo):
            if node == target:
                return not todo
            return any(path(i,todo-{i}) for i in follows[node]&todo)
        if path(source,K-{source}):
            hits.append(len(set(old)-{cells[i] for i in K}))
    assert min(hits) == 3*(len(P)-4)//2
    print(len(P), 'site local region:',len(seen),'meshes,',len(hits),
          'with both contacts, minimum loss',min(hits))


def check_patch():
    edges = [(i,i+1) for i in range(7)]+[(0,7),(2,6),(0,8),(7,9),(5,10)]
    count = 0
    for choice in product((0,1),repeat=len(edges)):
        G = [set() for i in range(11)]
        for flag,(a,b) in zip(choice,edges):
            if flag:
                G[a].add(b)
                G[b].add(a)
        if not all(len(g) == 2 for g in G[:8]):
            continue
        visited = {8,9,10}
        for _ in range(8):
            visited |= set().union(*(G[i] for i in visited))
        if len(visited) != 11:
            continue
        count += 1
        assert choice == (1,)*7 + (0,0,1,1,0)
    assert count == 1
    print('One forced pattern among',1<<len(edges),'edge subsets of the patch.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check_patch()
    for length in [2,4,6]:
        P,old,cuts = points(length)
        print('Square pyramid,',length,'steps, released cells',
              arm(P+[(-1,0,-1,1)],old,cuts))
        if length <= 4:
            enumerate_region(P,old)

    for length in [4,16,64,128]:
        P,old,cuts = compact(length)
        n = arm(P+[(-1,0,-1,1)],old,cuts)
        bits = max(abs(t).bit_length() for v in P for t in v)
        print('Compact arm:',length,'steps,',bits,'bits,',n,'released cells')
