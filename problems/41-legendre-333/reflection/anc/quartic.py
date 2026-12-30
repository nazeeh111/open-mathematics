"""The two column patterns, the obstruction at 73 and the surviving partners."""
from collections import Counter
from itertools import product,combinations
from math import isqrt
from cosines import table
from inversion import det,valuation
Z=[pow(2,k,37) for k in range(36)]

if not __debug__:
    raise SystemExit("Run Python without -O.")
LIMIT = 44733500


def vectors(cs):
    # Contribution of an opposite pair with coefficient +3 at j.
    return [tuple(6*(cs[(111+9*j*d)%333]-cs[(111-9*j*d)%333])
                  for d in range(1,19)) for j in range(1,19)]


def halves(forms,coeffs):
    # Enumerate all sign choices by successive doubling. The entries
    # have absolute value 1, except at the one or two marked pairs.
    a = [((),(0,)*18)]
    for f,c in zip(forms,coeffs):
        a = [(s+(k,),tuple(t+k*v for t,v in zip(u,f)))
             for s,u in a for k in (c,-c)]
    return a


def scan():
    z = vectors(table())
    trial = Counter()
    hits = Counter()
    patterns = set()
    # This time fix the heavy pair at position 1 and keep both of
    # its signs. In the ordinary case keep both signs at 1 as well.
    for count in range(3):
        for j in (range(1,18) if count==2 else [None]):
            sizes = [1]*18
            if count:
                sizes[0] = 3
            if count==2:
                sizes[j] = 3
            a = halves(z[:9],sizes[:9])
            b = halves(z[9:],sizes[9:])
            trial[count] += len(a)*len(b)
            for u,x in a:
                for v,y in b:
                    if abs(x[0]+y[0])>LIMIT or abs(x[1]+y[1])>LIMIT:
                        continue
                    if any(abs(i+k)>LIMIT for i,k in zip(x,y)):
                        continue
                    hits[count] += 1
                    s = (0,)+u+v+tuple(-t for t in (u+v)[::-1])
                    patterns.add(max(tuple(s[h*i%37] for i in range(1,19))
                                     for h in range(1,37)))
    print("reflection inputs",dict(trial),"passing",dict(hits),flush=True)
    assert trial=={0:262144,1:262144,2:4456448} and hits=={0:40}
    return patterns


def other(u):
    # Matrix of multiplication by T in the real period basis z^j+z^-j.
    a = [1]+[3*v for v in u[1:]]
    c = [sum(v*a[i-j] for i,v in enumerate(a)) for j in range(37)]
    t = [668*(j==0)-55-v for j,v in enumerate(c)]
    assert all(x%4==0 for x in t)
    t = [v//4 for v in t]
    b = [[t[i-j]+t[i+j]-2*t[j] for j in range(1,19)] for i in range(1,19)]
    n = det(b)
    assert n==251979314523335939006245233492679 and valuation(n,73)==1
    assert 73%37==36
    print("excluded norm",n,"valuation at 73",valuation(n,73),flush=True)



def check():
    assert isqrt(2001*10**12)+666<LIMIT
    patterns=scan()
    assert len(patterns)==2
    for s in patterns:
        c=(0,)+s+tuple(-v for v in s[::-1])
        if all(c[Z[j]]==(1,1,-1,-1)[j%4] for j in range(36)):
            a=[1]+[3*v for v in c[1:]]
            for k in (1,-1):
                b=[1]+[3*k*c[2*j%37]for j in range(1,37)]
                for d in range(37):
                    h=sum(x[j]*x[j-d]for x in (a,b)for j in range(37))
                    assert h==668*(d==0)-18
                    if d:
                        assert sum(c[j]*c[j-d] for j in range(37))==(-7 if pow(d,18,37)==1 else 5)
            assert [i for i in range(1,10)if pow(229,i,37)==1]==[9]
            assert 167**2-37*27**2==4*229
        else:other(c)
    profiles=set()
    for h in range(1,16,2):
        for a,b in product(range(-21,22,2),repeat=2):
            c=1-a-b
            if a<=b<=c and a*a+b*b+c*c+1+2*h*h==446:profiles.add((h,a,b,c))
    assert profiles=={(5,-13,-1,15),(11,-9,-1,11)}
    print('Profiles',sorted(profiles))
    def mul(x,y):return [sum(a*y[j-i]for i,a in enumerate(x))%1369 for j in range(37)]
    def power(x,k):
        a=[1]+[0]*36
        for z in bin(k)[2:]:
            a=mul(a,a)
            if z=='1':a=mul(x,a)
        return a
    e=[1]+[0]*36
    for i in range(1,37):e=mul(e,power([1]*i+[0]*(37-i),pow(i,4,37)))
    b=power(e,36)
    b[0]-=1
    y=[x-b[-1]for x in b]
    assert all(x%37==0 for x in y)and sum(y)%1369==0
    assert (6+21*5)%37==0
    assert len(set(Z))==36
    assert sorted({pow(j,2,37)for j in range(1,37)})==[i for i in range(1,37)if pow(i,18,37)==1]
    print('Both local character congruences verified.')

if __name__=='__main__':check()
