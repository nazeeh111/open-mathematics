"""Mixed power obstruction at (3,37), with no multiplier hypothesis.

Compute the real norm from Newton sums and traces. For the final case
evaluate the Kummer products in F_p[theta]/Phi_19, with the indicated
weight for all primes above a fixed primitive 111th root.
"""
from itertools import product
from math import prod
from separation import require
from pathlib import Path
import json

UNITS=(
    (223,58,7,1),
    (7993,1310,11,12),
    (53087527,28783594,3,18),
    (63606446800861,6795171628408,9,16),
    (964531291097262409,446798650510012776,15,2),
    (2716752035254212987426564493,1227080654586269460856876678,23,10),
)


def mixed_norm(columns):
    # h=w*z, w=h^37, z=h^75. The trace on K factors on the two roots.
    supp=[((37*t+75*j)%111,n) for j,c in columns.items() for t,n in enumerate(c) if n]
    a=[334]+[0]*110
    for i,b in supp:
        for j,c in supp:a[i-j]-=b*c
    terms=[(j,v) for j,v in enumerate(a) if v]
    tr=[(3*(i%3==0)-1)*(37*(i%37==0)-1) for i in range(111)]
    power=[1]+[0]*110
    sums=[0]
    elementary=[1]
    for n in range(1,37):
        power=[sum(v*power[i-j] for j,v in terms) for i in range(111)]
        # The real trace is half of the full absolute trace.
        u,r=divmod(sum(s*t for s,t in zip(power,tr)),2*3**n)
        require(not r,'power trace')
        sums.append(u)
        v,r=divmod(sum((-1)**(k-1)*elementary[n-k]*sums[k] for k in range(1,n+1)),n)
        require(not r,'Newton division')
        elementary.append(v)
    return elementary[36]


def c37(p,z):
    x=1
    for i in range(1,37):
        q=sum(pow(z,k,p) for k in range(i))
        x=x*pow(q,pow(i,4,37),p)%p
    f=pow(x,(p-1)//37,p)
    return next(k for k in range(37) if pow(z,k,p)==f)


def b19(p,z,w):
    # Work in the cyclotomic quotient, using (1 - t theta^i)^a
    # and gathering inverse z powers before taking the symbol.
    def mul(x,y):
        a=[0]*19
        for i,v in enumerate(x):
            for j,u in enumerate(y):
                a[(i+j)%19]+=v*u
        return [(v-a[18])%p for v in a[:18]]

    def power(v,n):
        a=unit
        while n:
            if n%2:a=mul(a,v)
            n//=2
            if n:v=mul(v,v)
        return a

    unit=[1]+[0]*17
    def times_pair(x,i,linear,square):
        y=x+[0]
        a=[v-linear*y[(j-i)%19]+square*y[(j-2*i)%19] for j,v in enumerate(y)]
        return [(v-a[18])%p for v in a[:18]]

    # For each residue i, u, k use also k+18. The two powers are equal.
    a=b=unit
    for u,k in product((1,-1),range(18)):
        t=pow(w,u,p)
        linear=t*(pow(z,2**k,p)+pow(z,-2**k,p))%p
        square=t*t%p
        for i in range(1,19):
            v=(pow(i,-1,19)*u*pow(15,-k,19)+9)%19-9
            if v>0:
                for _ in range(v):a=times_pair(a,i,linear,square)
            else:
                for _ in range(-v):b=times_pair(b,i,linear,square)
    e=next(k for k in range(1,19) if pow(p,k,19)==1)
    n=(p**e-1)//19
    top,bot=power(a,n),power(b,n)
    theta=[0,1]+[0]*16
    matches=[j for j in range(19) if mul(bot,power(theta,j))==top]
    require(len(matches)==1,'symbol log')
    return matches[0]*(18//e)%19


def configs():
    # U=sum x over j, V=sum y over j. The test includes all orderings.
    totals=set()
    for i,j in product(range(-5,6),repeat=2):
        u=i,j,1-i-j
        if sum(map(abs,u))>5:continue
        for k,l in product(range(-14,15),repeat=2):
            v=k,l,-k-l
            if sum(n*n for n in u+v)==223 and all((s+t)%2 for s,t in zip(u,v)):totals.add(u)
    require(len(totals)==9 and {tuple(sorted(u)) for u in totals}=={(-1,0,2),(0,0,1)},'three totals')
    noncentral=[]
    for i,j in product(range(-4,5),repeat=2):
        c=i,j,-i-j
        if 0<sum(map(abs,c))<=4:noncentral.append(c)
    first=(1,0,0)
    single=[v for v in noncentral if (v[1]-v[2])%3==0 and
            tuple(x+y for x,y in zip(first,v)) in totals]
    require(sorted(single)==[(-1,-1,2),(-1,2,-1)],'one off-center column')
    v=[tuple((j==i)-((j-i)%3==1) for j in range(3)) for i in range(3)]
    choices=[(i,j) for i,j in product(range(3),repeat=2)
             if tuple(sum(row) for row in zip(first,v[i],v[j])) in totals]
    require(choices==[(0,1),(1,0),(1,2),(2,1),(2,2)],'two off-center columns')
    return first,v


def verify(prove):
    a,v=configs()
    for i,j,p in [(0,1,63466691),(1,2,37517),(2,2,14781244979625105851359879934333)]:
        prove(p)
        n=mixed_norm({0:a,1:v[i],-1:v[j]})
        if i==j:
            prove(318127)
            require(n==(318127*p)**2,'real norm from the degree-18 subfield')
        else:
            require(n%p==0 and n%(p*p)!=0,'multiplicity one')
        require(p%111==110,'self-conjugate prime')
        print('mixed norm',i,j,n)
    t=mixed_norm({0:a,1:(-1,2,-1)})
    require(t==prod(p for p,h,c,b in UNITS) and len({s[0] for s in UNITS})==6,'split norm')
    for p,h,c,b in UNITS:
        prove(p)
        z,w=pow(h,75,p),pow(h,37,p)
        require(p%111==1 and pow(h,111,p)==1 and z!=1 and w!=1
                and (h+pow(h,-1,p)-108)%p==0,'residue root')
        require((c37(p,z),b19(p,z,w))==(c,b),'symbol calculation')
    left=[s for s in product((1,-1),repeat=6) if
          sum(b*row[2] for b,row in zip(s,UNITS))%37==0]
    require(len(left)==2 and all(sum(b*row[3] for b,row in zip(s,UNITS))%19 for s in left),
            'principal divisor sums')
    print('mixed norm',t,'symbol survivors 2 0')


if __name__=='__main__':
    from separation import primality
    data=json.loads((Path(__file__).resolve().parents[1]/'evidence'/'agreements.json').read_text())
    verify(primality(data['lucas']))
