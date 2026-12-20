"""Enumerate actual column choices in the two cyclic corrections."""
from cmath import exp,pi
from itertools import product
from random import Random
from math import sqrt

from spectra import twice_x, index


def permute(p,pairs):
    r=p.copy()
    for a,b in pairs:
        r[a],r[b]=r[b],r[a]
    return r


def both(p,a,b):
    return [x+y for x,y in zip(twice_x(permute(p,a)),twice_x(permute(p,b)))]


def rect(n,x,y):
    u,v=x
    l,r=y
    out=[0]*(1+n//2)
    for s,sign in ((u-l,1),(v-r,1),(u-r,-1),(v-l,-1)):
        out[index(n,s)]+=sign
    return out


def full(n,shift,rng):
    ids=list(range(n))
    rng.shuffle(ids)
    p=[ids.index(i) for i in range(n)]
    ext=[(ids[i],ids[-1-i]) for i in range(n//9)]
    starts=[n//3+i+2*shift*l for l in range(2) for i in range(shift)]
    inner=[(ids[i],ids[i+shift]) for i in starts]
    m=len(inner)
    def sample(u):
        a=[x for x,b in zip(inner,u) if b==-1]
        b=ext+[x for x,b in zip(inner,u) if b==1]
        return both(p,a,b)
    data=[(z,sample(z)) for z in product([1,-1],repeat=m)]
    ref=[sum(v[j] for _,v in data)/(1<<m) for j in range(1+n//2)]
    for bias in [[rng.choice([-.75,.25,.5,-.25]) for _ in inner] for _ in range(3)]:
        # twice X. The coefficient is minus the overlap length.
        target=ref.copy()
        for j,y in enumerate(inner):
            for x in ext:
                for d,z in enumerate(rect(n,x,y)):
                    target[d]-=shift*z*bias[j]
            for i,x in enumerate(inner[:j]):
                w=max(0,shift-abs(starts[i]-starts[j]))
                for d,z in enumerate(rect(n,x,y)):
                    target[d]-=w*z*bias[i]*bias[j]
        true=[0]*len(target)
        for signs,vec in data:
            prob=1
            for x,b in zip(signs,bias):
                prob*=.5*(1+x*b)
            for j,x in enumerate(vec):
                true[j]+=x*prob
        assert max(abs(u-v) for u,v in zip(target,true))<1e-7
        # Check both Fourier formulas, including all ranks in each interval.
        for k in range(n):
            def omega(x):
                return exp(2j*pi*k*x/n)
            def diff(e):
                return omega(e[0])-omega(e[1])
            left=sum(diff(e) for e in ext)
            right=sum(b*diff(e) for b,e in zip(bias,inner))
            lin=-2*shift*(left*right.conjugate()).real
            quad=0
            for j in range(n):
                co=[b*diff(e) for b,e,x in zip(bias,inner,starts) if x<=j<x+shift]
                quad-=abs(sum(co))**2-sum(abs(x)**2 for x in co)
            value=sum(2*(a-b)*omega(i).real for i,(a,b) in enumerate(zip(true,ref)))
            assert abs(lin+quad-value)<1e-6


def local(n,k,rng):
    a,b=n//3,n//5
    I=range(-k,k+1)
    outer=[(x%n,(x+a)%n) for x in I]
    active={v for e in outer for v in e}
    assert len(active)==2*len(I)
    all_edges=[(x,(x+b)%n) for x in range(n)
               if x not in active and (x+b)%n not in active]
    bins=[[] for _ in range(3)]
    for x in all_edges:
        j=next(j for j,t in enumerate(bins) if all(not set(x)&set(y) for y in t))
        bins[j].append(x)
    f=[0]+[rng.randrange(-50,51) for _ in range(n//2)]
    def at(x):
        return f[index(n,x)]
    for edges in bins:
        for _ in range(3):
            labels=[rng.random() for _ in range(n)]
            o=[]
            sig=[]
            for x,y in outer:
                flag=rng.randrange(2)
                bit=rng.choice([-1,1])
                sig.append(flag*bit)
                if flag:
                    z=(rng.random()/4,.75+rng.random()/4)
                    labels[x],labels[y]=z[::bit]
                    o.append((x,y))
                else:
                    labels[x],labels[y]=[.25+.5*rng.random() for _ in range(2)]
            active2=[]
            for x,y in edges:
                if rng.randrange(2):
                    labels[x]=labels[y]=.25+.5*rng.random()
                    active2.append((x,y))
                else:
                    labels[x],labels[y]=[.75*rng.randrange(2)+.25*rng.random() for _ in range(2)]
            order=sorted(range(n),key=labels.__getitem__)
            p=[order.index(i) for i in range(n)]
            for x,y in active2:
                if p[x]>p[y]:
                    p[x],p[y]=p[y],p[x]
            choices=[e for e in active2 if rng.randrange(2)]
            z0=both(p,[],o+active2)
            z1=both(p,choices,o+[e for e in active2 if e not in choices])
            direct=sum(v*(x-y) for v,x,y in zip(f,z1,z0))
            term=0
            for x,y in choices:
                for r,eps in zip(I,sig):
                    term+=eps*(at(x-r)-at(y-r)-at(x-r-a)+at(y-r-a))
            assert direct==2*term


if __name__=='__main__':
    gen=Random(19820117)
    for n in (44,45,88,91):
        for s in (1,2,3):
            full(n,s,gen)
    print("rank overlap, reference expectation and Fourier identities passed",flush=True)
    for n in (65,76,83,88,109):
        local(n,3,gen)
    print("sparse signed windows and both endpoint orders passed")
