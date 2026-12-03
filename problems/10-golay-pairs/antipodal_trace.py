"""Field-component counts for the odd-half antipodal trace condition."""
from argparse import ArgumentParser
from collections import Counter
from math import gcd
from golay_support import inverse


def components(m):
    if m<=1 or not m%2:
        raise ValueError('odd half-length greater than one required')
    orbit=[]
    for d in range(3,m+1,2):
        if m%d:continue
        t=2%d
        e=1
        while t not in (1,d-1):
            t=t*2%d;e+=1
        phi=sum(gcd(i,d)==1 for i in range(1,d))
        orbit.append((d,e,phi//(2*e),t==d-1))
    assert sum(e*r for d,e,r,inv in orbit)==m//2
    return orbit


def signature(m):
    orbits=components(m)
    fibers=Counter({0:1})
    for _,e,r,_ in orbits:
        for _ in range(r):
            nxt=Counter(fibers)
            for t,num in fibers.items():
                nxt[t+1]+=num*((1<<(e-1))-1)
            fibers=nxt
    return {1<<bits:count for bits,count in fibers.items() if count}


def two_count(m,j):
    choices=1
    for d,e,count,selfrec in components(m):
        if j%d:
            if selfrec:return 0
            choices <<= count
    return choices


def control(m):
    actual=Counter()
    for a in range(1<<(m//2)):
        x=1
        for j in range(1,m//2+1):
            if a>>(j-1)&1:x|=(1<<j)|(1<<(m-j))
        y=inverse(x,(1<<m)|1)
        if y is not None:actual[x^y]+=1
    assert dict(Counter(actual.values()))==signature(m)
    for j in range(1,m//2+1):
        assert two_count(m,j)==actual[(1<<j)|(1<<(m-j))]
    print(m,len(actual),signature(m))


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('half',type=int)
    parser.add_argument('--control',action='store_true')
    args=parser.parse_args()
    if args.control:
        if args.half>27:parser.error('direct enumeration supports half-lengths <=27')
        control(args.half)
    else:
        print('component types:',components(args.half))
        print('counts by number of roots:',signature(args.half))
