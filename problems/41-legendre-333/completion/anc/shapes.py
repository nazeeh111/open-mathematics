"""Independent affine comparisons of three encodings of identical nonconstant columns."""
from itertools import permutations,product
def orbit(z):
    eps,eta,j,s,t=z
    for e,h,a,b in ((eps,eta,(0,1,j),(0,s,t)),(eta,eps,(0,s,t),(0,1,j))):
        for x,y,w in permutations(range(3)):
            r=pow(a[y]-a[x],-1,37)
            for k in (-r,r):
                yield (e,h, (a[w]-a[x])*r%37, (b[y]-b[x])*k%37, (b[w]-b[x])*k%37)
def moments(z):
    e,h,u,s,t=z
    return (s*u-t)%37!=0 or (e-18+(h-18)*s*s)%37==0
def shapes():
    seen=set()
    for j in range(2,37):
        for s,t in permutations(range(1,37),2):
            for e,h in product((-1,1),repeat=2):
                z=(e,h,j,s,t)
                if z in seen:continue
                orb=set(orbit(z));assert z in orb
                seen.update(orb)
                v=min(orb)
                assert len({moments(t) for t in orb})==1
                yield v,len(orb),moments(v)
    assert len(seen)==4*35*36*35

def keys(reverse):
    records={}
    for v,n,ok in shapes():
        if not ok:continue
        if reverse:
            e,h,j,s,t=max(orbit(v),key=lambda a:(*a[2:],*a[:2]))
        else:e,h,j,s,t=v
        records[j,s,t]=records.get((j,s,t),0)|(1<<((e<0)+2*(h<0)))
    return [(*k,records[k])for k in sorted(records)]

def audit():
    rows=list(shapes())
    assert len(rows)==7440 and sum(n for _,n,k in rows)==176400
    assert sum(ok for _,n,ok in rows)==7195 and sum(n for _,n,k in rows if k)==171640
    assert [len(keys(k))for k in (False,True)]==[3584,1816]
    print('All shapes',len(rows),'after moments',sum(ok for _,n,ok in rows))

if __name__=='__main__':audit()
