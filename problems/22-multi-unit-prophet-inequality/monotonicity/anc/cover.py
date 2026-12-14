"""Check the rectangle covering and the scaled margin using rational arithmetic."""
import sys
from math import isqrt
from pathlib import Path
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("enable assertions")

S=1<<46
def rows(path):
    return [list(map(int,v.split())) for v in Path(path).read_text().splitlines()]

def lower_root(num,den):
    return F(isqrt(num*10**38//den),10**19)

def bound(k,m):
    if k==0:
        return lower_root(64*m,65)*(F(1525,10000)-F(103,1000*m))
    r=lower_root(k*m,k+m)
    R=r+F(1,10**19)
    d,e=R/m,R/k
    discount=F(82,10000) if k==1 else F(85,100000) if k==2 else F(0)
    return r*(F(1525,10000)+F(1175,10000)*r/k-F(15,1000)*e**2
              -F(1,10)*d*e-F(103,1000)*d*d-discount)

def main(files):
    groups=rows('rectangles.txt')
    assert 0<len(groups)<=100000
    got={}
    for f in files:
        for j,c,v,w in rows(f):
            assert j not in got
            got[j]=(c,v,w)
    assert set(got)==set(range(1,len(groups)+1))
    segments=[[] for _ in range(6001)]
    extreme=set()
    least=None
    free=0
    for j,g in enumerate(groups,1):
        k,K,m,M,r,l,s,n,*actions=g
        assert 2<=m<=M<=6000 and len(actions)==2*(n+1)
        c,v,w=got[j]
        if k==0:
            assert K==0 and M<=3000 and n==0 and actions==[2**30,0] and w==0
            extreme.update(range(m,M+1))
            num,den=M,1
            free+=1
        else:
            assert 1<=k<=K<=192000
            assert m>=6 or (k==K and m==M and k<64*m)
            num,den=K*M,K+M
            for a in range(m,M+1):
                segments[a].append((k,K))
        assert min(c,v,w)>=0 and F(c,S)<=bound(k,m)
        assert c>v+w and (c-v-w)**2*10**6*den>=S**2*num
        t=isqrt((c-v-w)**2*10**18*den//(S**2*num))
        least=min(least or (t,j),(t,j))
    assert extreme==set(range(2,3001))
    count=0
    for a in range(2,6001):
        top=64*a-1 if a<=3000 else 15
        next_k=1
        for k,K in sorted(segments[a]):
            if next_k>top:break
            assert k<=next_k,(a,next_k,k)
            next_k=max(next_k,K+1)
        assert next_k>top,(a,next_k,top)
        count+=top
    print(len(groups)-free,"rectangles cover",count,"required pairs.")
    print(free,"additional rows cover k >= 64 M for every M in [2,3000].")
    print("Smallest scaled lower bound in billionths",least[0],"at row",least[1])

if __name__=='__main__':
    main(sys.argv[1:])
