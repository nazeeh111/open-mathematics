"""Five local certificates for vertical contacts. Python 3.10+, no dependencies."""
from collections import Counter
from itertools import combinations

if not __debug__:
    raise RuntimeError("Use ordinary Python with assertions enabled.")

# The signs give the order of flips at B, starting from the A triangulation.
# Between each A owner and B owner of a marked side insert its external vertex.
P = ("0123+ 0134+", "A023 B123 A012 B014 A034 B134 0134 0123")
H = ("0134- 0123- 0345+", "A014 B012 A123 B023 0123 0134 0345 B035 A045 B345 A134")
J = ("0123- 0345- 0234+ 0124+",
     "A013 B014 B124 A123 B234 A345 B045 A035 0345 0234 0124 0123")
X = ("2348+ 1238- 0138- 4568+ 3458- 5678-",
     "A128 B123 A234 B345 A456 B567 A678 B578 5678 4568 A468 A248 2348 "
     "3458 B358 B038 A018 B013 0138 1238")
Y = ("2345+ 2358+ 1238- 0138- 3568- 3678-",
     "A128 B123 A234 B345 A245 2345 2358 A258 A568 B356 3568 3678 B367 A678 "
     "B378 B038 A018 B013 0138 1238")


def check(m, certificate):
    flips, path = (row.split() for row in certificate)
    assert len(set(path)) == len(path)
    assert all(len(t)==len(set(t))==4 and set(t)<=set("AB012345678"[:m+2]) for t in path)
    edges = {"".join(sorted((str(i), str((i+1)%m)))) for i in range(m)}
    top = {t[1:] for t in path if t[0]=="A"}
    sides = Counter("".join(e) for t in top for e in combinations(t,2))
    assert len(top)==m-2 and all(t=="".join(sorted(set(t))) for t in top)
    assert set(sides) >= edges and all(n==(1 if e in edges else 2) for e,n in sides.items())
    assert not any(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations(sides,2))

    lower = top.copy()
    for a,b,c,d,s in flips:
        assert a<b<c<d and s in "+-"
        before, after = {a+b+c, a+c+d}, {a+b+d, b+c+d}
        if s=="-":
            before, after = after, before
        assert before <= lower and not after & lower
        lower = (lower-before) | after
    mesh = ({"A"+t for t in top} | {"B"+t for t in lower} | {t[:4] for t in flips})
    assert set(path)==mesh and len(path)==2*(m-2)+len(flips)
    for u,v in zip(path, path[1:]+path[:1]):
        common = set(u) & set(v)
        if {u[0],v[0]}=={"A","B"}:
            e, = [e for e in edges if set(e)<=common]
            edges.remove(e)
        else:
            assert len(common)==3
    assert not edges


def packet_words(m):
    """All five-set restrictions, without quotienting by any symmetry."""
    packets = {(0,)*5}
    for s in (-1,1):
        for i in range(6):
            packets.add((s,)*i+(-s,)*(5-i))
        for i in range(5):
            packets.add((s,)*i+(0,)+(-s,)*(4-i))
    partial = [{}]
    for f in combinations(range(m),5):
        ids = list(combinations(f,4))
        partial = [w | dict(zip(ids,r)) for w in partial for r in packets
                   if all(w.get(q,s)==s for q,s in zip(ids,r))]
    return partial


def sign(w, indices):
    inversions = sum(a>b for a,b in combinations(indices,2))
    return (-1)**inversions * w[tuple(sorted(indices))]


def works(w,m,certificates):
    for certificate in certificates:
        for i in range(m):
            for d in (-1,1):
                for eps in (-1,1):
                    def matches(t):
                        q = [(i+d*int(c))%m for c in t[:4]]
                        return sign(w,q)==eps*(1 if t[4]=="+" else -1)
                    if all(matches(t) for t in certificate[0].split()):
                        return True
    return False


def local():
    for n,t in [(5,P),(6,H),(6,J),(9,X),(9,Y)]:
        check(n,t)
    pent, hexa = packet_words(5), packet_words(6)
    assert (len(pent),len(hexa))==(21,547)
    for w in pent:
        assert works(w,5,[P]) == any(w.values())
    counts = Counter()
    for w in hexa:
        if w[0,1,2,3] and w[0,1,2,3]==w[1,2,3,4]:
            assert works(w,6,[H])
        if works(w,6,[H]):
            counts[3] += 1
        elif works(w,6,[J]):
            counts[4] += 1
        else:
            counts[0] += 1
            p,q,r = (w[tuple(range(i,i+4))] for i in range(3))
            assert not (p and p==q)
            assert not (p and not q and r)
            if w[0,1,2,4]==0 and p and w[0,1,2,5]:
                assert w[0,1,2,5]==p
                assert p*w[0,1,3,5]>=0 and p*w[1,2,3,5]<=0
    assert counts=={3:348,4:84,0:115}
    print("Five certificates valid. Checked 21 pentagon words and 547 hexagon words.")
    print("Hexagon words covered at cost 3, then 4, then left over:",counts[3],counts[4],counts[0])


def explicit():
    # Two realizations of the residual configurations. The first has eight flat sites.
    def area(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def det(a,b,c,d):
        return (area(a,b,c)*d[2]-area(a,b,d)*c[2]
                + area(a,c,d)*b[2]-area(b,c,d)*a[2])
    a,b = (0,0,-100), (0,0,100)
    plane = [(0,5),(-3,4),(-5,1),(-4,-2),(-2,-4),(2,-4),(4,-2),(5,1),(3,4)]
    for height,cert in [(0,Y),(-1,X)]:
        v = [p+({3:1,6:height}.get(i,0),) for i,p in enumerate(plane)]
        assert all(det(a,*q)>0>det(b,*q) for q in combinations(v,3))
        assert all(det(a,b,u,w)>0 for u,w in zip(v, v[1:]+v[:1]))
        assert all(det(a,b,*q) for q in combinations(v,2))
        for t in cert[0].split():
            volume = det(*(v[int(c)] for c in t[:4]))
            assert volume*(1 if t[-1]=="+" else -1)>0
        words = {q:(s>0)-(s<0) for q in combinations(range(9),4)
                 for s in [det(*(v[i] for i in q))]}
        for i in range(9):
            def extract(first,m):
                return {q:sign(words,[(first+j)%9 for j in q])
                        for q in combinations(range(m),4)}
            assert not (works(extract(i,6),6,[H,J]) and works(extract(i+5,5),5,[P]))
    print("Integer configurations X and Y verified.")

if __name__ == "__main__":
    local()
    explicit()
