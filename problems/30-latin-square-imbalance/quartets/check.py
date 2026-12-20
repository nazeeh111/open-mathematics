"""Half-balanced row sets in known cyclic attainments and a general verifier."""
from itertools import combinations, permutations
from collections import Counter, defaultdict
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'checks'))
from attainment import lean_inputs

def sets(P):
    n=len(P);m=n//2; w=(1<<n)-1
    r=[sum((p<m)<<i for i,p in enumerate(row)) for row in P]
    u=defaultdict(list)
    for i,j in combinations(range(n),2):
        u[r[i]&r[j], r[i]|r[j]].append((i,j))
    for (a,b),rows in u.items():
        for i,j in rows:
            for k,l in u.get((w^b,w^a),[]):
                if j<k:yield (i,j,k,l)

def audit(P):
    n=len(P); m=n//2;assert n%6==4
    a=(n*(n+1)-2)//3
    D=lambda i,j:sum(abs(x-y) for x,y in zip(P[i],P[j]))
    assert all(set(row)==set(range(n)) for row in P+list(zip(*P)))
    assert all(D(i,j)-a in (0,2) for i,j in combinations(range(n),2))
    blocks=list(sets(P))
    distribution=Counter()
    for Q in blocks:
        T=sum(D(i,j)==a+2 for i,j in combinations(Q,2))
        gap=0
        for c in zip(*(P[i] for i in Q)):
            x,y,z,w=sorted(c)
            assert y<m<=z
            gap+=y-x-1+w-z-1
        assert gap==2*T-4
        distribution[T]+=1
    return distribution

def limited(n):
    p=[0]*n
    a=(n*(n+1)-2)//3
    stats=Counter();setstats=Counter()
    for order in permutations(range(1,n)):
        p[1:]=order
        if p[1]>p[-1]:continue
        if any(sum(abs(u-v) for u,v in zip(p,p[k:]+p[:k]))-a not in (0,2) for k in range(1,n//2+1)):continue
        P=[p[k:]+p[:k] for k in range(n)]
        data=audit(P);stats[sum(data.values())]+=1
        setstats.update(data)
        if data and stats[sum(data.values())]==1: print(p,data)
    print(n,stats,setstats)

if __name__=='__main__':
    for n,p in lean_inputs().items():
        if n%2==0: print('known',n,audit([p[i:]+p[:i] for i in range(n)]))
    limited(4)
    limited(10)

def lifts(l):
    # Use direct cyclic distances on actual rank permutations.
    n=4*l
    for A,B in permutations(range(l),2):
        for j in (0,1,2):
            for upper in (0,1):
                f=[2*(v if not (i//2) else (l-1-v))+i%2+2*l*(i//2)
                   for i in range(4) for v in range(l)]
                V=lambda x:l-1-x if upper else x
                a,b=sorted((V(A),V(B)))
                if b!=a+1: continue
                a=2*a+upper*2*l
                if j:
                    x,y=f.index(a+1),f.index(a+1+j)
                    f[x],f[y]=f[y],f[x]
                A0,B0=sorted((A,B),key=V)
                assert sorted(f)==list(range(n))
                for g in range(1,l):
                    total=sum(sum(abs(x-y) for x,y in zip(f,f[t:]+f[:t]))
                              for t in range(g,n,l))
                    base=16*l*l+16*sum(abs(v-(v+g)%l) for v in range(l))
                    c=lambda v:sum(V((v+i)%l)<V(A0) for i in (g,-g))
                    e=sum((A0+i)%l==B0 for i in (g,-g))
                    assert total==base+4*j*(c(A0)-c(B0))-2*e*(j!=0)

if __name__=='__main__':
    for l in (2,3,4,7,16,22): lifts(l)
    for j in (1,2):
        for e in range(3):
            for d in range(e-2,3-e):
                for b in range(5):
                    if (2*b+4*j*d-2*e)%16==0:
                        assert b==(e-2*d+8*(d==2) if j==1 else e+4*(d%2))
    print('Lift sums and residue cases passed.')
