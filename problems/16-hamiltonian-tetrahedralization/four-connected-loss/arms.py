"""Exact checks of the short-coordinate arm construction.

This is independent of the sign oracle and the main mesh generator. All
rows are written out with a positive last entry for homogeneous weight.
"""
from collections import Counter, defaultdict
from itertools import combinations
from functools import lru_cache


def plane(a,b,c):
    u,v,w,x=a
    i,j,k,l=b
    p,q,r,s=c
    return (-v*(k*s-l*r)+w*(j*s-l*q)-x*(j*r-k*q),
            u*(k*s-l*r)-w*(i*s-l*p)+x*(i*r-k*p),
            -u*(j*s-l*q)+v*(i*s-l*p)-x*(i*q-j*p),
            u*(j*r-k*q)-v*(i*r-k*p)+w*(i*q-j*p))


def sorted_key(*x):
    return tuple(sorted(x))


def shell(cells):
    ct=Counter(f for t in cells for f in combinations(t,3))
    assert max(ct.values())<=2
    return {f for f,n in ct.items() if n==1}


def create(k,style):
    n=2*k
    if style=='oct':
        P=[(1,0,0,1),(0,1,0,1),(-1,0,0,1),(0,-1,0,1),(0,0,1,1),(0,0,-1,1)]
        C=[sorted_key(i,(i+1)%4,4,5) for i in range(4)]
        starts=[(0,1,4,5),(2,3,4,5)]
    elif style=='flat':
        P=[(0,0,2,1),(1,0,-1,1),(0,1,-1,1),(-1,0,-1,1),(0,-1,-1,1)]
        C=[(0,1,2,4),(0,2,3,4)]
        starts=[(0,1,2,4)]
    else:
        P=[(1,0,0,1),(0,1,0,1),(0,0,1,1),(0,0,0,1)]
        C=[(0,1,2,3)]
        starts=[C[0]]
    L=(100*(len(P)+n*len(starts)))**10
    R=100*(n+1)**2
    chains={}
    for init in starts:
        x,y,u,v=(P[i] for i in init)
        base=init
        active=[]
        for j in range(1,n+1):
            l=(j+1)//2
            even=l*(j-l+1)
            odd=even-l
            assert even==sum(j-t for t in range(0,j,2))
            s=(R*l+even)*L**2
            t=(odd-R*l)*L
            row=tuple(R*((j+1)*L**3*x[d]-j*v[d])+s*y[d]+t*u[d] for d in range(4))
            assert row[-1]>0
            w=len(P)
            P.append(row)
            active.append((base,w))
            a,b,r,h=base
            base=(w,r,b,a)
        chains[sorted_key(*init)]=active
    if style!='flat':
        D=max(abs(x) for v in P for x in v)
        M=1024*(D+len(P)**3)**4
        P=[tuple(M*x+j**i for i,x in enumerate(v)) for j,v in enumerate(P)]
        assert M>(len(P)-1)**6
    return P,C,chains


def audit(k,style):
    P,C,chains=create(k,style)
    sz=len(P)
    base=sz-2*k*len(chains)
    @lru_cache(6000)
    def form(a,b,c):
        return plane(P[a],P[b],P[c])
    def ori(a,b,c,d):
        u,v,w,x=form(a,b,c)
        r,s,t,h=P[d]
        y=u*r+v*s+w*t+x*h
        return (y>0)-(y<0)
    def face(f,V):
        signs={ori(*f,z) for z in V-set(f)}
        if style=='flat' and set(f)<={1,2,3,4}:
            signs.discard(0)
        assert len(signs)==1 and 0 not in signs,(f,V,signs)
        return signs.pop()
    def order(cells,close):
        assert len(set(cells))==len(cells)
        assert all(len(set(a)&set(b))==3 for a,b in zip(cells,cells[1:]+cells[:int(close)]))
        owners=defaultdict(list)
        for c in cells:
            for v in c:
                t=tuple(x for x in c if x!=v)
                owners[t].append(ori(*t,v))
        for f,l in owners.items():
            if f in boundary:
                assert l==[boundary[f]]
            else:
                assert set(l)=={-1,1} and len(l)==2
    V=set(range(base))
    boundary={f:face(f,V) for f in shell(C)}
    original=set(C)
    assembled=[]
    counts=Counter()
    for initial in C:
        if initial not in chains:
            assembled.append(initial)
            continue
        chain=chains[initial]
        path=[initial]
        for j,((x,y,u,v),w) in enumerate(chain):
            later={t for _,t in chain[j:]}
            removed={sorted_key(x,y,u),sorted_key(x,y,v)}
            seen={f for f,d in boundary.items() if ori(*f,w)!=d}
            assert seen==removed,(w,seen,removed)
            for f in removed:
                s=boundary.pop(f)
                assert all(ori(*f,z)==(-s if z in later else s) for z in set(range(sz))-set(f))
            V.add(w)
            for a in (x,y):
                for b in (u,v):
                    t=sorted_key(w,a,b)
                    boundary[t]=face(t,V)
            original.update([sorted_key(w,x,y,u),sorted_key(w,x,y,v)])
            # Test every arm inverse flip by the two opposite cells.
            old={sorted_key(x,y,u,v),sorted_key(w,x,y,u),sorted_key(w,x,y,v)}
            added={sorted_key(w,x,u,v),sorted_key(w,y,u,v)}
            circuit=sorted((x,y,u,v,w))
            cofactor={tuple(circuit[:l]+circuit[l+1:]):(-1)**l*ori(*(circuit[:l]+circuit[l+1:])) for l in range(5)}
            assert len({cofactor[t] for t in old})==1
            assert len({cofactor[t] for t in added})==1
            assert cofactor[next(iter(old))]==-cofactor[next(iter(added))]!=0
            counts['circuits']+=1
            if j+1<len(chain):
                s=ori(x,w,y,u)
                assert s and ori(x,w,v,y)==s==ori(x,w,u,chain[j+1][1])
                for z in set(range(sz))-{x,w,y,u}:
                    assert (ori(x,w,y,z),ori(x,w,z,u))!=(s,s)
                    counts['gap sites']+=1
            if not j%2:
                before=path.index(sorted_key(x,y,u,v))
                entry=sorted_key(w,x,u,v)
                exit=sorted_key(w,y,u,v)
                forward=(x in path[before-1]) if before else (initial[0] in (x,u,v))
                if not forward:
                    entry,exit=exit,entry
                z=chain[j+1][1]
                path[before:before+1]=[entry,sorted_key(w,z,u,x if forward else y),
                                      sorted_key(w,z,u,y if forward else x),exit]
        (x,y,u,v),_=chain[0]
        assert set((x,u,v))<set(path[0]) and set((y,u,v))<set(path[-1])
        if style=='flat':
            path.reverse()
        assembled.extend(path)
    assert shell(assembled)==set(boundary)==shell(original)
    assert len(original-set(assembled))==3*k*len(chains)
    order(assembled,style=='oct')
    print(style,'k',k,'sites',sz,'max bits',max(abs(y).bit_length() for x in P for y in x),
          'loss',len(original-set(assembled)),dict(counts))


if __name__=='__main__':
    for d in (1,2,4,8,16):
        for shape in ('single','flat','oct'):
            audit(d,shape)
