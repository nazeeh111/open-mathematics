from tests import *
from random import Random
rng=Random(18417)
def aspoly(row,start=0):
    return {i:v for i,v in enumerate(row,start) if v}
def rev(x):
    return {-i:v for i,v in x.items()}
def plus(x,y,c=1):
    z=x.copy()
    for i,v in y.items():
        z[i]=z.get(i,0)+c*v
        if z[i]==0: del z[i]
    return z
def times(x,y):
    z=defaultdict(int)
    for i,u in x.items():
        for j,v in y.items():
            z[i+j]+=u*v
    return {i:v for i,v in z.items() if v}
def dot(w,h):
    return plus(times(rev(w[0]),h[0]),times(rev(w[1]),h[1]))
def det(f,h):
    return plus(times(f[0],h[1]),times(f[1],h[0]),-1)
def combo(u,v,e,f):
    return tuple(plus(times(a,e),times(b,f)) for a,b in zip(u,v))
def randompoly():
    return aspoly([rng.randrange(-6,7) for _ in range(7)],-3)
def div(x,n):
    assert all(a%n==0 for a in x.values())
    return {i:a//n for i,a in x.items()}
def dvd(x,n):
    return all(a%n==0 for a in x.values())
counts=Counter()
for n,rows in load().items():
    for x,y in sorted(rows):
        delta=-x[0]*y[-1]
        F=aspoly(x),aspoly(y)
        Fperp=tuple(map(aspoly,perp(x,y)))
        U=tuple(div(plus(u,v,delta),2) for u,v in zip(F,Fperp))
        V=tuple(div(plus(v,u,-delta),2) for u,v in zip(F,Fperp))
        assert dot(U,U)==dot(V,V)==dot(U,F)=={0:n}
        assert dot(V,F)=={0:-delta*n}
        assert not dot(U,V)
        assert det(F,U)=={n-1:delta*n} and det(F,V)=={n-1:n}
        E,G=randompoly(),randompoly()
        H0=combo(U,V,E,G)
        def check(H):
            d=det(F,H)
            for W in (U,V):
                assert times(F[0],dot(W,H))==plus(times(dot(W,F),H[0]),times(rev(W[1]),d))
            I,J=dot(U,H),dot(V,H)
            good=dvd(d,n)
            assert good==(dvd(I,n) and dvd(J,n))
            if good:
                e,f=div(I,n),div(J,n)
                assert combo(U,V,e,f)==H
                return e,f
        assert check(H0)==(E,G)
        counts['constructed']+=1
        test=(randompoly(),randompoly())
        counts['arbitrary accepted' if check(test) else 'arbitrary rejected']+=1
        if n==2:
            assert set(U[0])=={0}
            for l in range(1,5):
                for row in product((-1,1),repeat=2*l):
                    A,B=aspoly(row[:l]),aspoly(row[l:])
                    e,f=check((A,B))
                    assert all(abs(c)==1 for c in list(e.values())+list(f.values()))
                    assert len(e)+len(f)==l
                    assert set(e).isdisjoint({k+1 for k in f})
                    assert set(e)|{k+1 for k in f}==set(range(l))
                    counts['n=2 all sign H, lengths 1..4']+=1
print(counts)
