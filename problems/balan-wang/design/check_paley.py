"""Exact projective orbit and eigenvalue verifier. No numerical dependencies."""
import argparse
import itertools
import json
from math import comb, isqrt
from pathlib import Path


def require(ok,description):
    if not ok:
        raise ValueError(description)


def prime(p):
    require(type(p) is int and p>=5 and p%4==1 and
            all(p%d for d in range(2,isqrt(p)+1)), 'expected prime p = 1 mod 4')


def indices(s,p):
    return [i for i in range(p+1) if s>>i&1]


def seidel(p):
    r={x*x%p for x in range(1,p)}
    return [[0 if i==j else 1 if p in (i,j) or (i-j)%p in r else -1
             for j in range(p+1)] for i in range(p+1)]


def chart(p):
    # The unique fractional linear map from a given triple to (infinity,0,1).
    vertices=list(range(p+1))
    points=[(x,1) for x in range(p)]+[(1,0)]
    det=[[(x*w-y*z)%p for z,w in points] for x,y in points]
    tables={}
    for a,b,c in itertools.permutations(vertices,3):
        images=[]
        for i in vertices:
            top=det[i][b]*det[c][a]%p
            bot=det[i][a]*det[c][b]%p
            images.append(1 << (p if not bot else top*pow(bot,-1,p)%p))
        require(len(set(images))==p+1 and images[a]==1<<p and images[b]==1 and images[c]==2,
                'cross-ratio failure')
        tables[a,b,c]=tuple(images)
    return tables


def check_coverage(p,masks):
    prime(p)
    m=(p+1)//2
    flag=(1<<p)|3
    allbits=(1<<(p+1))-1
    require(masks and all(type(s) is int and 0<s<allbits and s&flag==flag and
                         s.bit_count()==m for s in masks),'bad representative')
    require(masks==sorted(set(masks)),'repeated or unsorted masks')
    maps=chart(p)
    group=2*len(maps)
    total=0
    for s in masks:
        stabilizer=0
        for t in (s,s^allbits):
            v=indices(t,p)
            for triple in itertools.permutations(v,3):
                g=maps[triple]
                image=sum(map(g.__getitem__,v))
                require(image>=s,'nonminimal representative')
                if image==s:
                    stabilizer+=1
        require(stabilizer>0 and group%stabilizer==0,'stabilizer order')
        total+=group//stabilizer
    require(total==comb(p+1,m),'orbit sizes do not sum to the number of half sets')
    return total


def charpoly(s,p,c):
    """Faddeev-LeVerrier for the principal Seidel matrix. Descending coefficients."""
    v=indices(s,p)
    a=[[c[i][j] for j in v] for i in v]
    m=len(v)
    w=[[int(i==j) for j in range(m)] for i in range(m)]
    coeff=[1]
    for k in range(1,m+1):
        z=[]
        for row in a:
            y=[0]*m
            for x,b in zip(row,w):
                if x==1:
                    y=[l+r for l,r in zip(y,b)]
                elif x==-1:
                    y=[l-r for l,r in zip(y,b)]
            z.append(y)
        d,r=divmod(-sum(z[i][i] for i in range(m)),k)
        require(r==0,'nonintegral characteristic polynomial coefficient')
        coeff.append(d)
        for i in range(m):
            z[i][i]+=d
        w=z
    require(all(not any(row) for row in w),'Cayley-Hamilton check failed')
    return coeff


def below(coeff,t,d,p,upper=False):
    # u/R rounds sqrt(p)*(1-t^2/d^2) down (lower bound) or up (upper bound).
    m=len(coeff)-1
    R=10**36
    u=isqrt(p*((d*d-t*t)*R)**2)//(d*d)+int(upper)
    # Every coefficient of det((u/R+x)I +/- C) must be strictly positive.
    for k in range(m):
        a=b=0
        for j in range(m-k+1):
            val=coeff[j]*comb(m-j,k)*u**(m-j-k)*R**j
            if j%2:
                b+=val
            else:
                a+=val
        if a<=abs(b):
            return False
    return True


def verify(r):
    require(r['format']=='bw-paley-v1','format')
    p,lo,hi,d,w=(r[k] for k in ('p','lo','hi','den','witness'))
    require(all(type(t) is int for t in (lo,hi,d,w)) and 0<lo<hi<d,'invalid bracket')
    masks=r['representatives']
    count=check_coverage(p,masks)
    c=seidel(p)
    require(w in masks and not below(charpoly(w,p,c),hi,d,p,True),'bad upper witness')
    for s in masks:
        require(below(charpoly(s,p,c),lo,d,p),f'failed lower at {s}')
    return (f'p={p}, m={(p+1)//2}: {lo}/{d} < omega <= {hi}/{d}, '
            f'{len(masks)} orbits cover {count} half sets, {count//2} omit infinity')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paths',nargs='+',type=Path)
    for path in parser.parse_args().paths:
        print(verify(json.loads(path.read_text())),flush=True)
