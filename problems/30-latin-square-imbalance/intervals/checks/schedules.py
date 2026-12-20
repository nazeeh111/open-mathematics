"""Integer schedules with two consecutive class weights and dyadic row sizes."""

from collections import Counter
from math import gcd
from random import Random


def groups(m,r):
    lower=(16*m+r-1)//r
    weights=[]
    w=1
    rest=m
    # At each occupied size retain many units, stopping at the last size.
    while rest>=3*lower*w:
        count=lower+(rest//w-lower)%2
        weights.extend([w]*count)
        rest-=w*count
        w*=2
    assert rest%w==0 and rest//w>=lower
    weights.extend([w]*(rest//w))
    assert sum(weights)==m and min(Counter(weights).values())>=lower
    return weights


def split(weights,e):
    out=[]
    for w in weights:
        if 0<e<w:
            for v,lo in [(e,0),(w-e,1)]:
                while v:
                    y=v&-v
                    out.append((y,lo))
                    v-=y
        else:
            out.append((w,int(e<=0)))
        e-=w
    return out


def apply(x,y,g,r,explicit=False):
    # N1=x,N2=y. Divide the two event weights by g.
    m=g*(402*x+403*y)
    d=r//g
    assert r%g==0 and m>r and gcd(m,2)==gcd(r,2)==g
    z=(r*x//m-(403-d)%403)%403
    a=r*x//m-z
    b=(d-402*a)//403
    assert 402*a+403*b==d
    assert r*x>=m*a and (r*x-m*a)%403==0
    plus=(r*x-m*a)//403
    rows=[(w,a+403*(1-h),b-402*(1-h)) for w,h in split(groups(m,r),plus)]
    assert sum(w for w,i,j in rows)==m
    assert sum(w*i for w,i,j in rows)==x*r
    assert sum(w*j for w,i,j in rows)==y*r
    assert min(min(i,j) for _,i,j in rows)>0
    for rank,events in [(1,x),(2,y)]:
        rem=[r]*events
        q=1
        while q<=max(i[0] for i in rows):
            degrees=[u[rank] for u in rows if u[0]==q]
            terminal=2*q>max(i[0] for i in rows)
            base=sum(degrees)//events
            uses=[base-(base-v)%2 for v in rem] if not terminal else rem.copy()
            delta=sum(degrees)-sum(uses)
            assert delta%2==0 and 0<=delta<=2*events
            for v in range(delta//2):
                uses[v]+=2
            assert all(0<=h<=len(degrees) for h in uses)
            assert max(abs(events*h-sum(degrees)) for h in uses)<=2*events
            assert sum(uses)==sum(degrees)
            rem=[(m0-a0)//2 for m0,a0 in zip(rem,uses)]
            # Check all Gale cut constraints using the compressed degree data.
            seen=0
            hist=Counter(uses)
            for size,n in enumerate(sorted(degrees,reverse=True),1):
                seen+=n
                assert seen<=sum(count*min(size,k) for k,count in hist.items())
            if explicit:
                # Havel-Hakimi, placing the units with highest outstanding demand.
                for n in sorted(uses,reverse=True):
                    degrees.sort(reverse=True)
                    for i in range(n):
                        degrees[i]-=1
                assert not any(degrees)
            q*=2
        assert not any(rem)
    return len(rows)


if __name__=="__main__":
    rng=Random(14031)
    tot=0
    for g in (1,2):
        for i in range(12):
            x=rng.randrange(11000,18000)
            y=rng.randrange(11000,18000)
            y+=int(g==1 and y%2==0)
            m=g*(402*x+403*y)
            r=g*((m//(g*(5+i)))|1)
            tot+=apply(x,y,g,r)
    print("24 flag schedules certified by integral cuts,",tot,"subgroups")
