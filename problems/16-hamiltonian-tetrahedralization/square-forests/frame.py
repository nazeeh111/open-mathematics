"""An iterative example for pentagonal openings with square regions.

Each step replaces consecutive rim sites y,z by s,t. A degree-four
site h represents one full quadrangle. Retain h as an actual vertex
for a simplicial realization.
"""

from collections import Counter
from itertools import combinations, product

from small_check import basis, trace, permitted


def fan(w, x):
    return [(x,a,b) for a,b in zip(w,w[1:]+w[:1])]


def base():
    w = [0,1,2,3,4]
    b = [5,6,7,8,9]
    faces = fan(b,10)
    for i in range(5):
        faces += [(w[i-1],w[i],b[i]), (b[i],b[(i+1)%5],w[i])]
    return w, faces


def extend(w, start, n):
    y,z,b,c,a = [w[(start+i)%5] for i in range(5)]
    d,e,f,h,x,t,s = range(n,n+7)
    w = list(w)
    w[start],w[(start+1)%5] = s,t
    faces = [(z,d,b), (d,h,t), (h,e,t), (e,f,s), (f,y,a),
             (d,b,t), (e,t,s), (f,s,a)]
    faces += fan([y,z,d,h,e,f],x)
    return w, faces, frozenset([h,e,x])


def adjacency(faces):
    neighbors = {}
    for t in faces:
        assert len(set(t)) == 3
        for v in t:
            neighbors.setdefault(v,set()).update(set(t)-{v})
    return neighbors


def check_short(faces, virtual):
    F = set(map(frozenset,faces))
    G = adjacency(faces)
    squares = {frozenset(G[h]) for h in virtual}
    found = set()
    for x,y in combinations(G,2):
        common = G[x] & G[y]
        if y in G[x]:
            for c in common:
                assert frozenset([x,y,c]) in F
        else:
            for u,v in combinations(common,2):
                if v not in G[u]:
                    cycle = frozenset([x,y,u,v])
                    assert cycle in squares
                    found.add(cycle)
    assert found == squares


def capped(w,faces,virtual,cycles):
    F = faces+fan(w,-1)
    sides = Counter(frozenset(e) for t in F for e in combinations(t,2))
    G = adjacency(F)
    assert len(set(map(frozenset,F))) == len(F) == 2*len(G)-4
    assert set(sides.values()) == {2}
    assert min(map(len,G.values()))>=4
    assert {x for x in G if len(G[x])==4} == virtual
    assert all(G[v].isdisjoint(virtual) for v in virtual)
    check_short(F,virtual)
    near = {-1}|set(w)|set().union(*(G[x] for x in w))
    for t in cycles:
        assert t.isdisjoint(near) and all(t-{v} <= G[v] for v in t)
    seen,layer = {-1},{-1}
    distance = 0
    while 10 not in seen:
        layer = set().union(*(G[x] for x in layer))-seen
        assert layer
        seen |= layer
        distance += 1
    return distance



def join(boundary, *pieces):
    """Directly join path lists on named contact sides."""
    choices = []
    for sides, requests in pieces:
        choices.append([[(sides[int(w[i])],sides[int(w[i+1])])
                         for i in range(0,len(w),2)] for w in requests])
    out = set()
    for factors in product(*choices):
        result = trace(sum(factors,[]),list(boundary))
        if result:
            out.add(result)
    return out


def extension():
    def table(n):
        return set(basis(n)[1:])
    t = table(3)
    j = join("ABCD",("ADu",t),("BCu",t))
    a = join("ABCDE",("ABik",j),("klE",t),("liCD",table(4)))
    b = join("ABCDEF",("ABikF",a),("klE",t),("liCD",j))
    c = join("ABCDEFG",("ABikFG",b),("klE",t),("liCD",j))
    assert len(c)==64
    minima = permitted()
    for loss in minima:
        x = join("ABCDEF",("AuDEF",table(5)-loss),("uBC",t))
        assert join("ABCDE",("pqrkBA",x),("krqpEDC",c)) == table(5)
    print("Sufficient inputs extended to full tables",len(minima))

def main():
    assert __debug__
    extension()
    w, faces = base()
    virtual, cycles, rims = set(), [], [set(w)]
    assert capped(w,faces,virtual,cycles) == 3
    for k in range(1,25):
        start = (0,0,2,2,4,4)[(k-1)%6]
        n = 11+7*(k-1)
        w, frame, triangle = extend(w,start,n)
        check_short(frame+fan(w,-1),{n+3})
        faces.extend(frame)
        virtual.add(n+3)
        if k%2:
            last = triangle
        else:
            cycles.append(last)
        if k%6==0:
            assert set(w).isdisjoint(set().union(*rims))
            rims.append(set(w))
        dist = capped(w,faces,virtual,cycles)
        assert len(set().union(*cycles))==3*(k//2)
        assert dist >= 2+k//6
        print(k,12+7*k,len(virtual),len(cycles),dist)


if __name__ == "__main__":
    main()
