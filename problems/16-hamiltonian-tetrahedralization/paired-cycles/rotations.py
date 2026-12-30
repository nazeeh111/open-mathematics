"""Two strict integer examples proving minimality among *rotations* of S and T."""
from itertools import combinations, product
from collections import Counter


PLANE = [(0,5),(-3,4),(-5,1),(-2,-4),(2,-4),(5,-2),(4,3)]
HEIGHTS = [[0,0,0,1,1,-1,-2], [0,0,0,1,-1,-1,-3]]
S = "1456+ 0146- 0134- 0123-"
T = "0146- 0134- 0123- 0456-"
A,B = (0,0,-100), (0,0,100)


def det(a,b,c,d):
    (u,v,w),(x,y,z),(i,j,k) = [[t-r for r,t in zip(a,row)] for row in (b,c,d)]
    return u*(y*k-j*z)-v*(x*k-i*z)+w*(x*j-y*i)


def check(pts):
    assert all(det(A,B,a,b)>0 for a,b in zip(pts,pts[1:]+pts[:1]))
    assert all(det(A,B,*q)!=0 for q in combinations(pts,2))
    assert all(det(A,*q)>0>det(B,*q) for q in combinations(pts,3))
    assert all(det(*q)!=0 for q in combinations(pts,4))
    hits=set()
    for tag,pattern in [("S",S),("T",T)]:
        for i,s in product(range(7),(-1,1)):
            if all(det(*(pts[(i+int(j))%7] for j in op[:4]))*
                   (1 if op[4]=="+" else -1)*s>0
                   for op in pattern.split()):
                hits.add((tag,i,s))
    return frozenset(hits)


def main():
    family=set()
    for j,heights in enumerate(HEIGHTS):
        rim=[p+(z,) for p,z in zip(PLANE,heights)]
        print("Base",j,sorted(check(rim)))
        for k,eps in product(range(7),(-1,1)):
            pts=[(a,b,eps*c) for a,b,c in rim[k:]+rim[:k]]
            found=check(pts)
            if j==0:
                expected={("S",(6-k)%7,-eps)}
            else:
                expected={("T",(5-k)%7,eps),("T",(6-k)%7,-eps)}
            assert found==expected
            family.add(found)
    assert len(family)==28
    solid={h for x in family if len(x)==1 for h in x}
    pairs={x for x in family if len(x)==2}
    assert len(solid)==14 and len(pairs)==14
    assert not any(solid&p for p in pairs)
    vertices=set().union(*pairs)
    assert len(vertices)==14 and not solid&vertices
    assert Counter(v for e in pairs for v in e)==Counter({v:2 for v in vertices})
    order=[("T",i%7,(-1)**i) for i in range(14)]
    assert pairs=={frozenset([a,b]) for a,b in zip(order,order[1:]+order[:1])}
    minima=[sub for sub in combinations(sorted(vertices),7) if all(set(sub)&pair for pair in pairs)]
    assert len(minima)==2 and all(len({s for t,i,s in sub})==1 for sub in minima)
    print("Strict hull and determinant tests passed for both bases and all relabelings.")
    print("14 distinct mandatory S rotations, and 14 T-pairs forming C14.")
    print("A vertex cover needs at least 7 choices in C14.")
    print("The only minimum choices take one fixed sign of T at all seven sites.")


if __name__=="__main__":
    main()
