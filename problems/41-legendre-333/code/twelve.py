"""Order twelve on the length-37 powers. No bound on individual letters."""
from itertools import product
from math import isqrt

if not __debug__:
    raise SystemExit("Disable Python optimization.")

I=[1,2,4]
H=[[pow(2,i+3*k,37)for k in range(12)]for i in range(3)]
orbits=[next(i for i,h in enumerate(H)if j in h)if j else -1 for j in range(37)]


def norm(t):
    (a,b,c),(d,e,f),(g,h,i)=[[sum(t[(j-k)%37]-t[-k]for k in o) for o in H]for j in I]
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def permitted(n):
    assert n>0 and n%37
    p=2
    while p*p<=n:
        e=0
        while n%p==0:
            n//=p
            e+=1
        if e%2 and pow(p,9,37)!=1:return False
        p+=1
    return pow(n,9,37)==1


def first():
    for i in range(1,12,2):
        m=9+6*i
        counts=[0]*4
        for a,b in product(range(-38,39),repeat=2):
            c=-(3+i)//2-a-b
            h=(a,b,c)
            if abs(c)>38 or h>min((b,c,a),(c,a,b)):continue
            s=(37*m+9)//12
            q=(37*(m*m+12*sum(x*x for x in h))-81)//12
            if s*s<=q:continue
            counts[0]+=1
            t=[m]+[h[o]for o in orbits[1:]]
            assert sum(t)==-9
            n=norm(t)
            r=norm([(167 if j==0 else 0)-5-v for j,v in enumerate(t)])
            if n<=0 or r<=0:continue
            counts[1]+=1
            if not permitted(n):continue
            counts[2]+=1
            if permitted(r):counts[3]+=1
        yield counts


def check():
    # Independently sieve using cycles, integer power traces and valuations
    # by a prime list. Iterate all ordered triples including all rotations.
    primes=[]
    for p in range(2,isqrt(167**3)+1):
        if all(p%q for q in primes if q*q<=p):primes.append(p)
    def possible(n):
        assert 0<n<=167**3 and n%37
        for p in primes:
            if p*p>n:break
            e=0
            while not n%p:
                n//=p
                e+=1
            if e%2 and p!=37 and 36 in {pow(p,k,37)for k in range(1,37)}:
                return False
        return n==1 or 36 not in {pow(n,k,37)for k in range(1,37)}
    rejected=total=0
    for m in range(15,76,12):
        for x,y in product(range(-75,76),repeat=2):
            z=(-m-9)//12-x-y
            if abs(z)>75:continue
            s=(37*m+9)//12
            q=(37*(m*m+12*(x*x+y*y+z*z))-81)//12
            if s*s<=q:continue
            t=[m]*37
            for j,h in enumerate((x,y,z)):
                for k in range(12):t[pow(8,k,37)*pow(2,j,37)%37]=h
            b=sum(t[i]*t[j]*t[(-i-j)%37] for i in range(37)for j in range(37))
            c=(37*b+729)//12
            n=(s**3-3*s*q+2*c)//6
            w=167**3-167**2*s+167*((s*s-q)//2)-n
            if min(n,w)<=0:continue
            total+=1
            if not possible(w)or not possible(n):rejected+=1
    assert total==rejected==1700
    return total


def verify():
    rows=list(first())
    assert rows==[[23,10,1,0],[79,32,4,0],[157,66,3,0],[269,112,3,0],[413,162,2,0],[584,186,7,0]]
    total=check()
    print('Order twelve on the powers',rows,'all orientations',total,flush=True)


if __name__=='__main__':verify()
