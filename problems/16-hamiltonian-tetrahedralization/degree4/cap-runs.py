"""Check the odd-run flip at every column and every pair of end ports of a nonagon fan."""
from itertools import combinations

rim = list(range(9))
bases = [frozenset((0,i,i+1)) for i in range(1,8)]
q, x = 9, 10
edges = lambda f: set(map(frozenset, combinations(sorted(f),2)))
checks = 0
for j,face in enumerate(bases):
    # Base coordinates (3i,3i^2,0); poles project onto the chosen centroid.
    center = tuple(sum(v**k for v in face) for k in (1,2))
    points = [(3*v,3*v*v,0) for v in rim] + [center+(-1,),center+(1,)]
    def volume(t):
        a,b,c,d = [points[i] for i in sorted(t)]
        u,v,w = ([r-s for r,s in zip(p,a)] for p in (b,c,d))
        return abs(sum(u[i]*(v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3]) for i in range(3)))
    def walk(columns):
        path = []
        pole = q
        for f in columns:
            path.append(f | {pole})
            pole = x if pole == q else q
            path.append(f | {pole})
        return path
    for l in edges(bases[0])-{bases[0]&bases[1]}:
        for r in edges(bases[-1])-{bases[-1]&bases[-2]}:
            left = face & bases[j-1] if j else l
            right = face & bases[j+1] if j+1<len(bases) else r
            middle, = edges(face)-{left,right}
            order = walk(bases[:j])+[e|{q,x} for e in (left,middle,right)]+walk(bases[j+1:][::-1])[::-1]
            assert l|{q} <= order[0] and r|{q} <= order[-1]
            assert len(set(order))==len(order)==15
            assert all(len(a&b)==3 for a,b in zip(order,order[1:]))
            assert all(map(volume,order))
            assert sum(map(volume,order))==sum(volume(f|{p}) for f in bases for p in (q,x))
            checks += 1
print(checks,'prescribed endpoint and flip-position checks')
