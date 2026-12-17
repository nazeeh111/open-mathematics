"""Exhaustive test of the twelve-site sphere in the boundary prescription lemma."""
from collections import Counter
from itertools import combinations
from math import prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def example():
    # Row of letters in each block around the nonagon and in the root.
    x,y,z,r=([s+str(i) for i in range(3)] for s in "xyzr")
    faces={tuple(r):0,tuple(x):1}
    label={}
    outer=[]
    for i in range(3):
        j=(i+1)%3
        faces[x[i],x[j],z[i]]=0
        faces[r[i],x[i],y[i]]=0
        faces[r[j],y[i],z[i]]=0
        faces[x[i],y[i],z[i]]=1
        faces[r[i],z[i-1],x[i]]=1
        faces[r[i],r[j],y[i]]=1
        label[x[i],x[j],z[i]]="B"+str(i)
        label[r[i],x[i],y[i]]="C"+str(i)
        label[r[j],y[i],z[i]]="D"+str(i)
        outer.extend(t+str(i) for t in "xCyDzB")
    sides=Counter(frozenset(e) for t in faces for e in combinations(t,2))
    assert len(faces)==20 and len(sides)==30 and set(sides.values())=={2}
    for e in sides:
        assert sorted(faces[t] for t in faces if e<=set(t))==[0,1]
    cycles={frozenset(t) for t in combinations(x+y+z+r,3)
            if all(frozenset(e) in sides for e in combinations(t,2))}
    assert cycles==set(map(frozenset,faces))
    H={(a,k) for t,k in label.items() for a in t if a not in r}
    rim={(outer[i],outer[(i+d)%18]):d for i in range(0,18,2) for d in (1,-1)}
    assert set(rim)<=H
    assert H-set(rim)=={("x"+str(i),"B"+str(i)) for i in range(3)}
    return outer,rim,H


def matchings(V,H):
    def visit(sites,row):
        if not sites:
            yield frozenset(row.items())
            return
        x=sites[0]
        for v,w in sorted(H):
            if v==x and w not in row.values():
                row[x]=w
                yield from visit(sites[1:],row)
                del row[x]
    return list(visit(V[::2],{}))


def acyclic(H):
    G=set(H)
    while G:
        deg=Counter(x for e in G for x in e)
        drop={e for e in G if min(deg[x] for x in e)==1}
        if not drop:
            return False
        G-=drop
    return True


def record(V,a,b):
    succ={**dict(b),**{t:x for x,t in a}}
    seen=set()
    parts=[]
    # The polygon (j,-j^2), j=0,...,17, is traversed clockwise.
    def weight(x,y):
        i,j=V.index(x),V.index(y)
        return i*j*(j-i)
    for x in V:
        if x in seen:
            continue
        cycle=[x]
        while succ[cycle[-1]]!=x:
            cycle.append(succ[cycle[-1]])
        assert not seen.intersection(cycle)
        seen.update(cycle)
        circ=sum(weight(k,succ[k]) for k in cycle)
        assert circ
        parts.append((set(cycle),1 if circ>0 else -1,abs(circ)))
    return parts,[weight(u,v) for u,v in b]


def coefficient(values,m):
    return sum(prod(a) for a in combinations(values,m))


def test():
    V,rim,H=example()
    allm=matchings(V,H)
    F=[(a,b,*record(V,a,b),acyclic(H-b)) for b in allm for a in allm if not a&b]
    print("matchings",len(allm),"ordered",len(F),"cycle-breaking",sum(r[-1] for r in F))
    sharp=frozenset(("y"+str(i),"D"+str(i)) for i in range(3))
    assert {rim[e] for e in sharp}=={1}
    bad=[]
    for n in range(4):
        eligible=covered=0
        for E in combinations(sorted(rim),n):
            rows=[r for r in F if set(E)<=r[1]]
            if not rows:
                continue
            eligible+=1
            if not any(r[-1] for r in rows):
                bad.append(frozenset(E))
                assert n==3 and len({rim[e] for e in E})==1
            if n==3 and len({rim[e] for e in E})==1:
                continue
            covered+=1
            by_cover={}
            terms=[]
            site={x for x,_ in E}
            for a,b,parts,w,tree in rows:
                fixed=sum(d for C,d,_ in parts if C&site)
                free=[h for C,_,h in parts if not C&site]
                key=a|b
                val=(fixed,len(free),prod(free))
                assert by_cover.setdefault(key,val)==val
                terms.append((sum(d for C,d,h in parts),w,tree))
            a0=min(info[0] for info in by_cover.values())
            assert max(info[0] for info in by_cover.values())<=a0+1
            m=min(info[1] for info in by_cover.values())
            lead=sum(t for _,k,t in by_cover.values() if k==m)
            assert lead>0
            for j in range(m+1):
                vals=[((-1 if ((d-a0-m)//2)%2 else 1)*coefficient(w,j),tree)
                      for d,w,tree in terms]
                assert sum(x for x,ok in vals if not ok)==0
                assert sum(x for x,_ in vals)==(lead if j==m else 0)
        print("size",n,"feasible",eligible,"within theorem",covered)
    assert sharp in bad
    survivors={b for _,b,*_ in F if sharp<=b}
    assert len(survivors)==1
    b=next(iter(survivors))
    assert not acyclic(H-b)
    assert {("x"+str(i),"C"+str(i)) for i in range(3)}<=b
    assert {("z"+str(i),"B"+str(i)) for i in range(3)}<=b
    print("failed same-sign triples",len(bad),"including the specified triple")


if __name__=="__main__":
    test()
