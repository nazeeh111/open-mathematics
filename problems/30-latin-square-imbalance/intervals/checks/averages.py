"""Integer lattice and changes by relabeling rows of cyclic position tables."""
from fractions import Fraction
from itertools import combinations, permutations
from random import Random


def profile(n, repaired):
    rank = list(range(n))
    if repaired:
        rank[1],rank[2]=rank[2],rank[1]
    return [sum(abs(rank[x]-rank[(x+d)%n]) for x in range(n))//2 for d in range(n)]


def swap(f, pairs):
    g=f.copy()
    for i,j in pairs:
        g[i],g[j]=g[j],g[i]
    return g


def vector(n, pairs):
    v=[0]*n
    for i,j in pairs:
        v[i],v[j]=1,-1
    return v


def difference(n,p,left,right,h):
    f=list(range(n))
    a=swap(f,left)
    b=swap(f,right)
    c=swap(a,right)
    u,v=vector(n,left),vector(n,right)
    for x,y in combinations(f,2):
        def at(g):
            return p[(g[y]-g[x])%n]
        assert at(f)-at(a)-at(b)+at(c)==h*(u[x]*v[y]+v[x]*u[y])


def rect(z,i,j,k,l,v):
    for a,b,m in [(i,k,1),(i,l,-1),(j,k,-1),(j,l,1)]:
        z[a][b]+=v*m
        z[b][a]+=v*m


def reduce_basis(n,rng):
    z=[[0]*n for _ in range(n)]
    for _ in range(n*n):
        rect(z,*rng.sample(range(n),4),rng.randint(-1000,1000))
    assert all(sum(r)==0 for r in z)
    for i,j in combinations(range(2,n),2):
        rect(z,i,0,j,1,-z[i][j])
    assert z[0][1]==0 and all(z[0][u]==-z[1][u] for u in range(2,n))
    for i in range(3,n):
        rect(z,0,1,i,2,-z[0][i])
    assert not any(any(row) for row in z)


def simultaneous(n,p,rng):
    k=n//3
    def make_pairs(g,shift):
        edges=[]
        for r in range(g):
            v=list(range(shift+r,shift+k,g))
            edges.extend(zip(v[::2],v[1::2]))
        assert len(edges)>=n//30
        return rng.sample(edges,n//30)
    d=1
    while 2*d<=n//8:d*=2
    j=d*d
    while j:
        a,b=min(d,j),max(1,j//d)
        assert a*b==j
        difference(n,p,make_pairs(a,0),make_pairs(b,n-k),2*j)
        j//=2


def main():
    rng=Random(1237)
    for n in range(7,41):
        p=profile(n,False)
        q=profile(n,True)
        assert all(p[i]==i*(n-i) for i in range(n))
        assert all(q[i]-p[i]==(min(i,n-i)==1)-(min(i,n-i)==2) for i in range(1,n))
        difference(n,q,[(0,1)],[(2,3)],-1)
        for x,y in permutations(range(1,min(n//2,6)),2):
            difference(n,p,[(0,x)],[(x+1,x+y+1)],2*x*y)
        reduce_basis(n,rng)
    for n in (88,91,96,100,109,121,128,256):
        simultaneous(n,profile(n,False),rng)
        reduce_basis(n,rng)
    for n in range(88,501):
        b=Fraction((n-2)*(n-1+2*(n%2)),12*n*n)
        fac=Fraction(n-4,n) if n%2 else 1
        assert b*fac/10 > Fraction(2,3*n)+Fraction(1,10000)
    print("row relabelings, unit and dyadic changes, lattice basis and norm margins passed")


if __name__=="__main__":
    main()
